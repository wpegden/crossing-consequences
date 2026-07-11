import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: OrdinaryDrawingFiniteEdgeOrder]
lemma OrdinaryDrawingFiniteEdgeOrder {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ edgeOrder : List G.edgeFinset,
      edgeOrder.Nodup ∧ ∀ e : G.edgeFinset, e ∈ edgeOrder := by
-- BODY
  classical
  refine ⟨(Finset.univ : Finset G.edgeFinset).toList, ?_, ?_⟩
  · exact Finset.nodup_toList _
  · intro e
    simp
