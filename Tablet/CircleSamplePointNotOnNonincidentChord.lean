import Tablet.CircleLineNoThreePoints

open Classical
noncomputable section

-- [TABLET NODE: CircleSamplePointNotOnNonincidentChord]
lemma CircleSamplePointNotOnNonincidentChord
    {c a b z : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hab : a ≠ b)
    (ha : dist a c = r)
    (hb : dist b c = r)
    (hz : dist z c = r)
    (hza : z ≠ a)
    (hzb : z ≠ b) :
    z ∉ openSegment ℝ a b := by
-- BODY
  intro hzopen
  have segment_subset_line :
      segment ℝ a b ⊆ line[ℝ, a, b] := by
    intro p hp
    rw [segment_eq_image_lineMap] at hp
    rcases hp with ⟨t, _ht, hpt⟩
    rw [← hpt]
    exact AffineMap.lineMap_mem_affineSpan_pair t a b
  have hzline : z ∈ line[ℝ, a, b] :=
    segment_subset_line (openSegment_subset_segment ℝ a b hzopen)
  exact
    CircleLineNoThreePoints (c := c) (x := a) (y := b)
      (u := a) (v := b) (w := z) (r := r) hab
      (left_mem_affineSpan_pair ℝ a b)
      (right_mem_affineSpan_pair ℝ a b)
      hzline ha hb hz hab hza.symm hzb.symm
