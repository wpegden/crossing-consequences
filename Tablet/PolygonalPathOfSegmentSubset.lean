import Tablet.PolygonalPath

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathOfSegmentSubset]
lemma PolygonalPathOfSegmentSubset
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (p q : EuclideanSpace ℝ (Fin 2)) :
    segment ℝ p q ⊆ S →
      ∃ η : PolygonalPath,
        η.source = p ∧ η.target = q ∧ η.carrier ⊆ S := by
-- BODY
  intro hsegS
  let η : PolygonalPath :=
    { vertices := [p, q]
      vertices_nonempty := by simp
      source := p
      target := q
      source_eq_head := by simp
      target_eq_last := by simp
      carrier :=
        ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ∪
          {z | ∃ i : ℕ, ∃ hi : i + 1 < [p, q].length,
            z ∈ segment ℝ [p, q][i] [p, q][i + 1]}
      carrier_eq := rfl }
  refine ⟨η, rfl, rfl, ?_⟩
  intro z hz
  change z ∈
      (({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ∪
        {z | ∃ i : ℕ, ∃ hi : i + 1 < [p, q].length,
          z ∈ segment ℝ [p, q][i] [p, q][i + 1]}) at hz
  rcases hz with hz_end | hz_seg
  · rcases hz_end with hz_eq | hz_eq
    · subst z
      exact hsegS (left_mem_segment ℝ p q)
    · subst z
      exact hsegS (right_mem_segment ℝ p q)
  · rcases hz_seg with ⟨i, hi, hzi⟩
    have hi_lt_two : i + 1 < 2 := by simpa using hi
    have hi0 : i = 0 := by omega
    subst i
    simpa using hsegS hzi
