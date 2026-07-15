import Tablet.FinitePolygonalSet

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixEventUniqueListedSegment]
lemma EndpointSidePrefixEventUniqueListedSegment
    (K : FinitePolygonalSet)
    (z direction : EuclideanSpace ℝ (Fin 2)) :
    z ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2))) →
      (∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        s ∈ K.segments ∧
          z ∈ openSegment ℝ s.1 s.2 ∧
          ¬ ∃ c : ℝ, s.2 - s.1 = c • direction) →
      ∃! s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        s ∈ K.segments ∧
          z ∈ openSegment ℝ s.1 s.2 ∧
          ¬ ∃ c : ℝ, s.2 - s.1 = c • direction := by
-- BODY
  intro hzpoints hexists
  rcases hexists with ⟨s, hsK, hzs, hsdir⟩
  refine ⟨s, ⟨hsK, hzs, hsdir⟩, ?_⟩
  intro t ht
  by_contra hst
  have hzlisted := K.segment_intersections_listed s t hsK ht.1
      (Ne.symm hst) z
      (openSegment_subset_segment ℝ s.1 s.2 hzs)
      (openSegment_subset_segment ℝ t.1 t.2 ht.2.1)
  exact hzpoints hzlisted
