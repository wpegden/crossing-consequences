import Tablet.FinitePolygonalSetCyclicSuccessorPiecesContained

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetListedSegmentsCoveredByCyclicPieces]
lemma FinitePolygonalSetListedSegmentsCoveredByCyclicPieces
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier)
    (D : FinitePolygonalSetCyclicTraversalCuts J K) :
    ∀ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      s ∈ K.segments →
        segment ℝ s.1 s.2 =
          ⋃ q : {q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points} //
              segment ℝ q.1 (D.successor q).1 ⊆ segment ℝ s.1 s.2},
            segment ℝ q.1.1 (D.successor q.1).1 := by
-- BODY
  sorry
