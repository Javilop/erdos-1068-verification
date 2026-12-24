# Erdős #1068 · verification of a negative answer

**Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer** constructed a graph of chromatic number ℵ₁ in which **no subgraph** is infinitely vertex-connected. In particular there is no countable one. They contributed equally to the mathematics and Lean formalization and acknowledge assistance from OpenAI systems. See their [authorship record](https://github.com/Ghuffy1/erdos1068-jsp-submission/blob/77b2ad088652305b96ae794a0fa29dbecad05fdf/AUTHORS.md), [proof repository](https://github.com/Ghuffy1/erdos1068-jsp-submission/tree/77b2ad088652305b96ae794a0fa29dbecad05fdf) and [manuscript](https://github.com/Ghuffy1/erdos1068-jsp-submission/blob/77b2ad088652305b96ae794a0fa29dbecad05fdf/paper/erdos-1068-counterexample.pdf).

This repository provides a reproducible check for [Erdős Problem a Day #1068](https://erdosproblemaday.com/problem/1068). Credit for the counterexample and its formalization belongs to those four authors. The contribution here is verification, including a Lean adapter, source comparison and test harness. The tracker determines its own status.

## What is checked

The [original question](https://www.erdosproblems.com/1068) asks whether every graph of chromatic number ℵ₁ contains a countable infinitely vertex-connected subgraph. [EPAD1068.lean](EPAD1068.lean) checks three precise conclusions.

- `EPAD1068.answer` negates the universal proposition in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/1068.lean), with the exact equality to ℵ₁, a countable vertex set, and the induced subgraph on that set.
- `EPAD1068.witness` exhibits a graph on continuum many vertices with that exact chromatic cardinal and excludes **every** infinitely connected subgraph, including subgraphs with edges removed. This uses the authors’ proof of the equivalence with connectivity after every finite vertex deletion on an infinite graph. The equivalence holds for arbitrary simple graphs.
- `EPAD1068.arbitrary_subgraphs` directly negates the countable, arbitrary-subgraph version in the language of paths.

The [connectivity definition](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Connectivity.lean) requires at least two vertices. Each pair of distinct vertices must have infinitely many distinct simple paths with pairwise disjoint interiors. The adapter proves that this forces infinitely many vertices and explicitly rules out the empty and singleton cases. A countable candidate is therefore countably infinite. The [chromatic cardinal](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Coloring/Vertex.lean) is the infimum of the cardinalities of proper color sets.

## Reproduce

From the repository root on Linux or macOS with Git, Python 3.9+ and [Elan](https://github.com/leanprover/elan) on the path, run

```sh
elan toolchain install leanprover/lean4:v4.34.1
python3 -u verify.py
```

The [GitHub Actions workflow](.github/workflows/verify.yml) runs the same command with the official Linux Lean archive checked by SHA-256. Internet access and several GB of temporary storage are required. The script keeps mathlib in the ignored `.replay/` directory and makes a fresh temporary directory for each proof build. To reuse an already populated, clean mathlib checkout at the exact revision shown below, set `MATHLIB_HOME` to its absolute path. This optional mode reads the dependencies and compiled cache in place.

1. Fetch the six unchanged Lean files at the authors’ commit `77b2ad088652305b96ae794a0fa29dbecad05fdf` and check every SHA-256. This repository does not bundle the upstream files.
2. Fetch the question and two definition files from both the [earlier Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/blob/7d1a8c9912747679d0093f6d1216420c33ee5ffa/FormalConjectures/ErdosProblems/1068.lean) and the [revision linked above](https://github.com/google-deepmind/formal-conjectures/blob/5f2098d5aa4410777edbbc2d49b5b8671eec7835/FormalConjectures/ErdosProblems/1068.lean). Verify all six hashes. Compare the underlying propositions after removing the earlier answer marker and compare the three definition texts byte for byte.
3. Build the six proof modules and the adapter. Generate `SourceCheck.lean` locally. It elaborates the extracted definitions in a separate namespace and checks each by definitional equality (`rfl`). It assigns the proof to the negation of the extracted question and derives the earlier counterexample target `¬ (True ↔ question)`. The open theorem's proof placeholder is never imported.
4. Check 20 transitive axiom reports. The main results use exactly `propext`, `Classical.choice` and `Quot.sound`. Two elementary boundary checks are axiom-free.
5. Require Lean to reject both an altered cardinal (ℵ₂) and a version admitting singleton witnesses. Require the verification code to reject a corrupted file and a synthetic axiom report containing an extra axiom.
6. Run `leanchecker --fresh -v SourceCheck`. This replays the module and its imports in an empty environment using Lean’s own kernel. A successful run ends with `PASS: Erdős #1068 negative answer, statement checks, controls and kernel replay.`

## Versions and provenance

The [authors’ setup](https://github.com/Ghuffy1/erdos1068-jsp-submission/blob/77b2ad088652305b96ae794a0fa29dbecad05fdf/README.md) uses Lean 4.35.0-rc2 and mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. This verification uses Lean **4.34.1** (commit `5045d0056413266e57c625dcd7c365b10e377c52`) and mathlib [`d13f23b723b8a846827a245b89c10fc7d3f11612`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612), with the transitive dependencies pinned in that revision’s manifest. No changes were made to the six Lean files. The verification checks the relevant definitions and proposition in this environment without building the entire Formal Conjectures project.

[Conjectures.io](https://conjectures.io/results/d5e35e41-6e20-43fa-8e9a-acead5e2bd48) and [Plasma’s earlier review](https://erdosproblems.ai/wiki/problems/set_theory/E1068/claims/2026_11_15_howe_huffman_kohlmeyer_kruer) describe a related single-file submission. The source checked here is the authors’ public six-file JSP project, which includes the finite-deletion equivalence. The authors also document [the provenance of the Formal Conjectures definitions](https://github.com/Ghuffy1/erdos1068-jsp-submission/blob/77b2ad088652305b96ae794a0fa29dbecad05fdf/THIRD_PARTY_NOTICES.md).

## Verification credit

Javi Lopez coordinated this check. OpenAI Codex (GPT-6) prepared the verification files and automated tests. The original authors retain full credit for the mathematical result and its formalization. This is a reproducibility check, with no claim to a first solution or to human peer review.
