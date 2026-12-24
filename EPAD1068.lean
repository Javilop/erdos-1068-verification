import AxiomAudit

/-!
Independent statement checks for the counterexample of Will Howe, Grant Huffman,
Jensen Kohlmeyer and Liam Kruer. The six imported files are fetched unchanged.
-/

open Cardinal SimpleGraph

namespace EPAD1068
open Erdos1068.Construction

/-- Negation of the current Formal Conjectures proposition for Erdős #1068. -/
theorem answer :
    ¬ (∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ s : Set V, s.Countable ∧ InfinitelyConnected (G.induce s)) := by
  intro claim
  obtain ⟨s, _, hs⟩ := claim Vertex graph chromaticCardinal_eq
  exact no_infinitelyConnected_induce s hs

/-- The subgraph may omit edges. This rules out *all* its possible vertex sets. -/
theorem witness :
    ∃ (V : Type) (G : SimpleGraph V), Cardinal.mk V = Cardinal.continuum ∧
      G.chromaticCardinal = ℵ_ 1 ∧ ∀ H : G.Subgraph, ¬ H.coe.InfinitelyConnected :=
  ⟨Vertex, graph, vertex_cardinality, chromaticCardinal_eq,
    fun H h => Erdos1068.no_finiteDeletionConnected_subgraph H h.finiteDeletionConnected⟩

/-- Negative answer using arbitrary subgraphs and the path definition. -/
theorem arbitrary_subgraphs :
    ¬ (∀ (V : Type) (G : SimpleGraph V), G.chromaticCardinal = ℵ_ 1 →
      ∃ H : G.Subgraph, H.verts.Countable ∧ H.coe.InfinitelyConnected) := by
  obtain ⟨V, G, _, hχ, hG⟩ := witness
  intro claim
  obtain ⟨H, _, hH⟩ := claim V G hχ
  exact hG H hH

/-- Even without a countability restriction, the graph must have at least two vertices. -/
theorem at_least_two {V : Type*} {G : SimpleGraph V} (h : G.InfinitelyConnected) :
    ∃ u v : V, u ≠ v :=
  h.1.exists_pair_ne

/-- A candidate satisfying the path definition necessarily has infinitely many vertices. -/
theorem infinitely_many {V : Type*} {G : SimpleGraph V} (h : G.InfinitelyConnected) :
    Infinite V :=
  h.finiteDeletionConnected.1

/-- In particular, vacuous connectivity on the empty graph or a singleton is excluded. -/
theorem no_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    ¬ G.InfinitelyConnected := by
  intro h
  obtain ⟨u, v, huv⟩ := at_least_two h
  exact huv (Subsingleton.elim u v)

end EPAD1068

#print axioms EPAD1068.answer
#print axioms EPAD1068.witness
#print axioms EPAD1068.arbitrary_subgraphs
#print axioms EPAD1068.at_least_two
#print axioms EPAD1068.infinitely_many
#print axioms EPAD1068.no_subsingleton
