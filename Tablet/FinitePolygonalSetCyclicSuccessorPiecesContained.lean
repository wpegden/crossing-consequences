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
            segment ℝ p.1 (D.successor p).1 ⊆ segment ℝ s.1 s.2) ∧
      (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        D.arcCarrier p = segment ℝ p.1 (D.successor p).1) ∧
      (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        openSegment ℝ p.1 (D.successor p).1 ⊆ D.arcInterior p) ∧
      (∀ (p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points})
          (v : EuclideanSpace ℝ (Fin 2)),
        v ∈ K.points → v ∉ openSegment ℝ p.1 (D.successor p).1) ∧
      (∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        p ≠ q →
          Disjoint (openSegment ℝ p.1 (D.successor p).1)
            (openSegment ℝ q.1 (D.successor q).1)) := by
-- BODY
  sorry
