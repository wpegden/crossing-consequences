import Tablet.FinitePolygonalSetListedSegmentsCoveredByCyclicPieces

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetOpenIntersectionPartition]
lemma FinitePolygonalSetOpenIntersectionPartition
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier)
    (D : FinitePolygonalSetCyclicTraversalCuts J K) :
    ∀ a b : EuclideanSpace ℝ (Fin 2),
      (∀ v : EuclideanSpace ℝ (Fin 2), v ∈ K.points →
          v ∉ openSegment ℝ a b) →
        (∀ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          s ∈ K.segments →
            ¬ ∃ p q : EuclideanSpace ℝ (Fin 2),
              p ≠ q ∧ segment ℝ p q ⊆ segment ℝ a b ∩ segment ℝ s.1 s.2) →
        K.segments.sum (fun s =>
          Set.ncard (openSegment ℝ a b ∩ openSegment ℝ s.1 s.2)) =
          K.points.attach.sum fun p =>
            Set.ncard (openSegment ℝ a b ∩ openSegment ℝ p.1 (D.successor p).1) := by
-- BODY
  sorry
