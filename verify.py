#!/usr/bin/env python3
"""Replay the published #1068 proof and check the EPAD-facing statements."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time
import urllib.request

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".replay"
MATH = "d13f23b723b8a846827a245b89c10fc7d3f11612"
LEAN = "5045d0056413266e57c625dcd7c365b10e377c52"
AUTHORS = "77b2ad088652305b96ae794a0fa29dbecad05fdf"
EARLY = "7d1a8c9912747679d0093f6d1216420c33ee5ffa"
BOARD = "5f2098d5aa4410777edbbc2d49b5b8671eec7835"
JSP = {
    "GraphDefinitions": "5ba82ce2f262eb5020a1c0eb13c22039256e5bb9890b8c2b0900f0a8acceefce",
    "Erdos1068": "03881c40af9048649e9aba69b48703d6508d67b041d762834e83409c5efb9f7d",
    "ConnectivityBridge": "8001097bc8c876a8365f2b256c06538e9a1c03f87b0106fa3e1a68ecef75ce79",
    "JSP1068": "2c2230a1f461dd098dfce51f8db7988026ab10dc200f4ac0e3914a2df7b87cff",
    "StatementAudit": "c00739bd523c3f86c62722afe924b4a03b022c0968e13ce675fb4a8345bc71d9",
    "AxiomAudit": "a22e17847936e33977a926c58fd0a2a5ed9d4f82cf294e33706575c04f156708",
}
FC = {
    "FormalConjectures/ErdosProblems/1068.lean": (
        "665acabaa35cfb58cbec50871f8f5893aea171309dde133a39237f22bb565d87",
        "adf2c52d6ddfcf58156064eff7f985ba3969337ff4442f435abf7e553d0a3f1a"),
    "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean": (
        "187f90d068841805d03038f3bcf69b12a2fe423ab3f7865722fc0973fc762157",
        "d8a809e4c507a7e120c92ea87603486b068e5140a293eed5cb5736d06f1c5b87"),
    "FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean": (
        "eefba705cef22c0c9e9886eb64212373f296f4d814c0c86061271e793f8281ea",
        "8359fad57eb96580a08bb35bf4fe83526b5d49bda8db727a067be5ee18055e28"),
}


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def checked(data, digest, name):
    require(hashlib.sha256(data).hexdigest() == digest, f"SHA-256 mismatch: {name}")
    return data


def fetch(repo, rev, path, digest):
    url = f"https://raw.githubusercontent.com/{repo}/{rev}/{path}"
    for attempt in range(4):
        try:
            with urllib.request.urlopen(url, timeout=60) as response:
                data = response.read()
            checked(data, digest, path)
            print(f"Verified {digest}  {repo}@{rev[:10]}/{path}")
            return data
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2 ** attempt)


def extract(files):
    # The September version has an answer marker. The December version is a question.
    match = re.search(r"theorem erdos_1068 :(?: answer\(sorry\) ↔)?\s+(.+?) := by",
                      files["1068.lean"], re.S)
    require(match, "Missing FC proposition")
    def declaration(filename, start):
        text = files[filename]
        require(text.count(start) == 1, "Missing or ambiguous FC declaration")
        return text[text.index(start):].split("\n\n", 1)[0]
    return (match[1], declaration("Vertex.lean", "noncomputable def chromaticCardinal."),
            declaration("Connectivity.lean", "def InternallyDisjoint "),
            declaration("Connectivity.lean", "def InfinitelyConnected "))


def bridge(parts):
    question, chromatic, disjoint, connected = parts
    # Compile only the three definitions in a separate namespace. The source
    # question is used as a type, never as an imported open theorem.
    return f"""import EPAD1068
open Cardinal SimpleGraph

namespace Source1068
{chromatic}

variable {{V : Type*}} {{G : SimpleGraph V}}
open Finset List
{disjoint}

{connected}

theorem chromatic_eq (H : SimpleGraph V) :
    chromaticCardinal H = H.chromaticCardinal := rfl
theorem disjoint_eq {{u v x y : V}} (p : G.Walk u v) (q : G.Walk x y) :
    InternallyDisjoint p q = SimpleGraph.InternallyDisjoint p q := rfl
theorem connected_eq (H : SimpleGraph V) :
    InfinitelyConnected H = H.InfinitelyConnected := rfl
end Source1068

theorem board1068 : ¬ ({question}) := EPAD1068.answer
theorem original1068 : ¬ (True ↔ ({question})) :=
  fun h => board1068 (h.mp True.intro)
#print axioms board1068
#print axioms original1068
"""


def run(cmd, cwd, **kwargs):
    return subprocess.run(cmd, check=True, cwd=cwd, text=True, **kwargs)


def git(repo, *args):
    return run(["git", "--no-optional-locks", "-c", "pack.threads=1", "-c",
                "index.threads=1", *args], repo, stdout=subprocess.PIPE).stdout.strip()


def checkout(path, url, revision, readonly):
    if not readonly and not (path / ".git").exists():
        path.mkdir(parents=True, exist_ok=True)
        git(path, "init", "-q")
        git(path, "remote", "add", "origin", url)
        git(path, "fetch", "-q", "--depth=1", "origin", revision)
        git(path, "checkout", "-q", "--detach", revision)
    require(git(path, "rev-parse", "HEAD") == revision, f"Unexpected revision in {path}")
    require(not git(path, "status", "--porcelain", "--untracked-files=no"),
            f"Modified tracked sources in {path}")
    print(f"Verified {path.name} {revision}")


def dependencies(modules):
    readonly = bool(os.getenv("MATHLIB_HOME"))
    ml = Path(os.environ["MATHLIB_HOME"]).resolve() if readonly else WORK / "mathlib"
    checkout(ml, "https://github.com/leanprover-community/mathlib4", MATH, readonly)
    lock = checked((ml / "lake-manifest.json").read_bytes(),
                   "8f67b2cf24143ac091cdb425e886c2164b2fc2d6fbccd6db9454b697f9541a67",
                   "mathlib/lake-manifest.json")
    dirs = [ml]
    for dep in json.loads(lock)["packages"]:
        path = ml / ".lake/packages" / dep["name"]
        checkout(path, dep["url"], dep["rev"], readonly)
        dirs.append(path)
    if not readonly:
        run(["lake", "exe", "cache", "get", *modules], ml)
    libs = [d / ".lake/build/lib/lean" for d in dirs]
    for name in modules:
        require((libs[0] / (name.replace(".", "/") + ".olean")).is_file(),
                f"Missing mathlib module: {name}")
    return [str(d) for d in libs if d.is_dir()]


def sources(folder):
    for name, digest in JSP.items():
        data = fetch("Ghuffy1/erdos1068-jsp-submission", AUTHORS, name + ".lean", digest)
        (folder / (name + ".lean")).write_bytes(data)
    extracts = []
    for i, rev in enumerate([EARLY, BOARD]):
        files = {Path(path).name: fetch("google-deepmind/formal-conjectures", rev, path,
                                        hashes[i]).decode() for path, hashes in FC.items()}
        extracts.append(extract(files))
    require(extracts[0] == extracts[1], "Different FC questions or definitions")
    print("Both source questions and all three extracted definitions agree byte for byte.")
    (folder / "SourceCheck.lean").write_text(bridge(extracts[1]), encoding="utf-8")
    shutil.copyfile(ROOT / "EPAD1068.lean", folder / "EPAD1068.lean")
    return extracts[1][0]


def audit(log, names):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    found = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log)
    require([name for name, _ in found] == names, "Missing, duplicate or unexpected axiom output")
    for name, printed in found:
        axioms = {x.strip() for x in printed.split(",")} if printed else set()
        expected = set() if name in {"EPAD1068.at_least_two", "EPAD1068.no_subsingleton"} else allowed
        require(axioms == expected, f"Unexpected axioms for {name}: {axioms}")


def controls(folder, question, flags):
    # Both altered statements must fail at the proof term itself, with a type mismatch.
    q = " ".join(question.split())
    edits = [q.replace("ℵ_ 1", "ℵ_ 2"),
             q.replace("InfinitelyConnected (G.induce s)",
                       "(InfinitelyConnected (G.induce s) ∨ Subsingleton s)")]
    require(len(set([q, *edits])) == 3, "Could not apply statement mutations")
    code = "import EPAD1068\nopen Cardinal SimpleGraph\n"
    for altered in edits:
        code += f"example : ¬ ({altered}) := EPAD1068.answer\n"
    (folder / "Negative.lean").write_text(code, encoding="utf-8")
    result = subprocess.run([*flags, "Negative.lean"], cwd=folder, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    errors = re.findall(r"Negative\.lean:(\d+):\d+: error(?:\([^)]+\))?: (.*)", result.stdout)
    require(result.returncode == 1 and [line for line, msg in errors
            if msg.lower().startswith("type mismatch")] == ["3", "4"] and len(errors) == 2,
            "Unexpected negative-control diagnostics:\n" + result.stdout)
    print("Rejected changed chromatic cardinal and vacuous singleton connectivity.")
    for label, probe in [
        ("extra axiom", lambda: audit("'board1068' depends on axioms: [propext, Classical.choice, Quot.sound, Extra]",
                                      ["board1068"])),
        ("corrupt source", lambda: checked((folder / "JSP1068.lean").read_bytes() + b"\n",
                                          JSP["JSP1068"], "JSP1068.lean")),
    ]:
        try:
            probe()
        except RuntimeError as err:
            print(f"Rejected {label} ({err}).")
        else:
            raise RuntimeError(f"Missed negative control: {label}")


def verify():
    os.chdir(ROOT)
    os.environ.update(LEAN_NUM_THREADS="1", OMP_NUM_THREADS="1", RAYON_NUM_THREADS="1",
                      MATHLIB_NO_CACHE_ON_UPDATE="1")
    os.environ.pop("LEAN_PATH", None)
    version = run(["lean", "--version"], ROOT, stdout=subprocess.PIPE).stdout.strip()
    print(version)
    require("version 4.34.1," in version and LEAN in version, "Unexpected Lean version")
    WORK.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=WORK) as tmp:
        folder = Path(tmp)
        question = sources(folder)
        modules = re.findall(r"^import (Mathlib\.\S+)$",
                             (folder / "GraphDefinitions.lean").read_text(), re.M)
        require(len(modules) == 9, "Unexpected dependency count")
        libs = dependencies(modules)
        os.environ["LEAN_PATH"] = os.pathsep.join([str(folder), *libs])
        flags = ["lean", "-j1", "-s65536", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                 "-DwarningAsError=true"]
        names, output = [], []
        for mod in [*JSP, "EPAD1068", "SourceCheck"]:
            name = mod + ".lean"
            contents = (folder / name).read_text(encoding="utf-8")
            # A preliminary token check on these pinned files, separate from the axiom audit.
            code = re.sub(r"/-.*?-/", "", contents, flags=re.S)
            require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", code),
                    f"Forbidden token in {name}")
            names.extend(re.findall(r"^#print axioms ([\w.]+)$", contents, re.M))
            print(f"Checking {name}")
            result = subprocess.run([*flags, "-o", mod + ".olean", name], cwd=folder,
                                    text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            print(result.stdout, end="")
            require(result.returncode == 0, f"Lean rejected {name}")
            output.append(result.stdout)
        require(len(names) == len(set(names)) == 20 and "EPAD1068.answer" in names,
                "Unexpected audit coverage")
        audit("\n".join(output), names)
        print("Verified 20 axiom reports.")
        controls(folder, question, flags)
        print("Replaying SourceCheck and all imports from an empty Lean environment")
        run(["leanchecker", "--fresh", "-v", "SourceCheck"], folder)
        print("PASS: Erdős #1068 negative answer, statement checks, controls and kernel replay.")


if __name__ == "__main__":
    verify()
