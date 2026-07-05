import Tablet.FinitePolygonalSetCyclicSuccessorOrder

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicSuccessorPiecesContained]
lemma FinitePolygonalSetCyclicSuccessorPiecesContained
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier)
    (D : FinitePolygonalSetCyclicTraversalCuts J K) :
    (J.carrier =
      ⋃ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        segment ℝ p.1 (D.successor p).1) ∧
      (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        ∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          s ∈ K.segments ∧
            segment ℝ p.1 (D.successor p).1 ⊆ segment ℝ s.1 s.2) := by
-- BODY
  sorry
