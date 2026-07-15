import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: FourVertexPolygonalArc]
lemma FourVertexPolygonalArc
    (a b c d : EuclideanSpace ℝ (Fin 2))
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (habc : segment ℝ a b ∩ segment ℝ b c = {b})
    (hbcd : segment ℝ b c ∩ segment ℝ c d = {c})
    (had : Disjoint (segment ℝ a b) (segment ℝ c d)) :
    ∃ Γ : PolygonalArc,
      Γ.vertices = [a, b, c, d] ∧
        Γ.source = a ∧
          Γ.target = d ∧
            Γ.carrier =
              segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c d := by
-- BODY
  let E := EuclideanSpace ℝ (Fin 2)
  have hac : a ≠ c := by
    intro hac_eq
    have ha_left : a ∈ segment ℝ a b := left_mem_segment ℝ a b
    have ha_right : a ∈ segment ℝ c d := by
      simpa [hac_eq] using left_mem_segment ℝ c d
    exact Set.disjoint_left.mp had ha_left ha_right
  have had_ne : a ≠ d := by
    intro had_eq
    have ha_left : a ∈ segment ℝ a b := left_mem_segment ℝ a b
    have ha_right : a ∈ segment ℝ c d := by
      simpa [had_eq] using right_mem_segment ℝ c d
    exact Set.disjoint_left.mp had ha_left ha_right
  have hbd : b ≠ d := by
    intro hbd_eq
    have hb_left : b ∈ segment ℝ a b := right_mem_segment ℝ a b
    have hb_right : b ∈ segment ℝ c d := by
      simpa [hbd_eq] using right_mem_segment ℝ c d
    exact Set.disjoint_left.mp had hb_left hb_right
  have hd_not_open_ab : d ∉ openSegment ℝ a b := by
    intro hd
    exact Set.disjoint_left.mp had (openSegment_subset_segment ℝ a b hd)
      (right_mem_segment ℝ c d)
  have hc_not_open_ab : c ∉ openSegment ℝ a b := by
    intro hc
    exact Set.disjoint_left.mp had (openSegment_subset_segment ℝ a b hc)
      (left_mem_segment ℝ c d)
  have ha_not_open_bc : a ∉ openSegment ℝ b c := by
    intro ha
    have ha_inter : a ∈ segment ℝ a b ∩ segment ℝ b c :=
      ⟨left_mem_segment ℝ a b, openSegment_subset_segment ℝ b c ha⟩
    rw [habc] at ha_inter
    exact hab (by simpa using ha_inter)
  have hd_not_open_bc : d ∉ openSegment ℝ b c := by
    intro hd
    have hd_inter : d ∈ segment ℝ b c ∩ segment ℝ c d :=
      ⟨openSegment_subset_segment ℝ b c hd, right_mem_segment ℝ c d⟩
    rw [hbcd] at hd_inter
    have hdc : d = c := by simpa using hd_inter
    exact hcd hdc.symm
  have ha_not_open_cd : a ∉ openSegment ℝ c d := by
    intro ha
    exact Set.disjoint_left.mp had (left_mem_segment ℝ a b)
      (openSegment_subset_segment ℝ c d ha)
  have hb_not_open_cd : b ∉ openSegment ℝ c d := by
    intro hb
    exact Set.disjoint_left.mp had (right_mem_segment ℝ a b)
      (openSegment_subset_segment ℝ c d hb)
  refine ⟨
    { vertices := [a, b, c, d]
      length_ge_two := by norm_num
      source := a
      target := d
      source_eq_head := by simp
      target_eq_last := by simp
      carrier := segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c d
      relativeInterior :=
        (segment ℝ a b ∪ segment ℝ b c ∪ segment ℝ c d) \
          ({a, d} : Set E)
      carrier_eq := ?_
      relativeInterior_eq := rfl
      simple_vertices := by simp [hab, hbc, hcd, hac, had_ne, hbd]
      segment_intersections := ?_
      vertices_avoid_nonincident_interiors := ?_ },
    by simp⟩
  · ext z
    constructor
    · intro hz
      rcases hz with (hz | hz) | hz
      · exact ⟨0, by norm_num, by simpa using hz⟩
      · exact ⟨1, by norm_num, by simpa using hz⟩
      · exact ⟨2, by norm_num, by simpa using hz⟩
    · rintro ⟨i, hi, hz⟩
      have hi' : i + 1 < 4 := by simpa using hi
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · exact Or.inl (Or.inl (by simpa using hz))
      · exact Or.inl (Or.inr (by simpa using hz))
      · exact Or.inr (by simpa using hz)
  · intro i j hi hj hij
    have hi' : i + 1 < 4 := by simpa using hi
    have hj' : j + 1 < 4 := by simpa using hj
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl <;>
        rcases hj_cases with rfl | rfl | rfl
    · omega
    · simpa using habc
    · simpa [show (2 : ℕ) ≠ 0 + 1 by omega] using had.inter_eq
    · omega
    · omega
    · simpa using hbcd
    · omega
    · omega
    · omega
  · intro i k hi hk hki hkine
    have hi' : i + 1 < 4 := by simpa using hi
    have hk' : k < 4 := by simpa using hk
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · rcases hk_cases with rfl | rfl | rfl | rfl
      · exact (hki rfl).elim
      · exact (hkine rfl).elim
      · simpa using hc_not_open_ab
      · simpa using hd_not_open_ab
    · rcases hk_cases with rfl | rfl | rfl | rfl
      · simpa using ha_not_open_bc
      · exact (hki rfl).elim
      · exact (hkine rfl).elim
      · simpa using hd_not_open_bc
    · rcases hk_cases with rfl | rfl | rfl | rfl
      · simpa using ha_not_open_cd
      · simpa using hb_not_open_cd
      · exact (hki rfl).elim
      · exact (hkine rfl).elim
