import Mathlib.Tactic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Tablet.PolygonalPath

open Classical
noncomputable section

set_option maxHeartbeats 1200000

-- [TABLET NODE: PolygonalPathFiniteOccurrenceLocalCuts]
lemma PolygonalPathFiniteOccurrenceLocalCuts
    (α : PolygonalPath) (F U : Set (EuclideanSpace ℝ (Fin 2))) :
    Set.Finite (α.carrier ∩ F) →
      IsOpen U →
        (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
            (x : EuclideanSpace ℝ (Fin 2)),
            x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
              x ∈ F → x ∈ U) →
          (∀ v : EuclideanSpace ℝ (Fin 2), v ∈ α.vertices → v ∉ F) →
            ∃ (cutBefore cutAfter :
                ∀ (i : ℕ), i + 1 < α.vertices.length →
                  EuclideanSpace ℝ (Fin 2) →
                    EuclideanSpace ℝ (Fin 2)),
              (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                  (x : EuclideanSpace ℝ (Fin 2)),
                  x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                    x ∈ F →
                      cutBefore i hi x ∈ openSegment ℝ α.vertices[i] x ∧
                        cutAfter i hi x ∈ openSegment ℝ x α.vertices[i + 1] ∧
                          cutBefore i hi x ∈ U \ F ∧
                            cutAfter i hi x ∈ U \ F ∧
                              segment ℝ (cutBefore i hi x) (cutAfter i hi x) ∩ F =
                                {x}) ∧
                (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                    (y : EuclideanSpace ℝ (Fin 2)),
                    y ∈ segment ℝ α.vertices[i] α.vertices[i + 1] →
                      y ∈ F →
                        ∃ x : EuclideanSpace ℝ (Fin 2),
                          x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] ∧
                            x ∈ F ∧
                              y ∈ segment ℝ (cutBefore i hi x)
                                (cutAfter i hi x)) := by
-- BODY
  intro hfinite hUopen hoccU hverticesAvoid
  let E := EuclideanSpace ℝ (Fin 2)
  have segment_subset_carrier :
      ∀ (i : ℕ) (hi : i + 1 < α.vertices.length),
        segment ℝ α.vertices[i] α.vertices[i + 1] ⊆ α.carrier := by
    intro i hi z hz
    rw [α.carrier_eq]
    right
    exact ⟨i, hi, hz⟩
  have exists_local :
      ∀ (i : ℕ) (hi : i + 1 < α.vertices.length) (x : E),
        x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
          x ∈ F →
            ∃ u v : E,
              u ∈ openSegment ℝ α.vertices[i] x ∧
                v ∈ openSegment ℝ x α.vertices[i + 1] ∧
                  u ∈ U \ F ∧
                    v ∈ U \ F ∧
                      x ∈ segment ℝ u v ∧
                        segment ℝ u v ∩ F = {x} := by
    intro i hi x hxOpen hxF
    let A : E := α.vertices[i]
    let B : E := α.vertices[i + 1]
    have hA_mem_vertices : A ∈ α.vertices :=
      List.getElem_mem (l := α.vertices) (n := i) (Nat.lt_of_succ_lt hi)
    have hB_mem_vertices : B ∈ α.vertices :=
      List.getElem_mem (l := α.vertices) (n := i + 1) hi
    have hA_notF : A ∉ F := hverticesAvoid A hA_mem_vertices
    have hB_notF : B ∉ F := hverticesAvoid B hB_mem_vertices
    have hx_ne_A : x ≠ A := by
      intro h
      exact hA_notF (by simpa [A, h] using hxF)
    have hx_ne_B : x ≠ B := by
      intro h
      exact hB_notF (by simpa [B, h] using hxF)
    have hxOpenAB : x ∈ openSegment ℝ A B := by
      simpa [A, B] using hxOpen
    have hAB : A ≠ B := by
      intro hABeq
      have hx_eq_A : x = A := by
        simpa [A, B, hABeq] using hxOpen
      exact hx_ne_A hx_eq_A
    have hxU : x ∈ U := hoccU i hi x (by simpa [A, B] using hxOpenAB) hxF
    obtain ⟨η, hηpos, hηball⟩ := Metric.isOpen_iff.mp hUopen x hxU
    rw [openSegment_eq_image_lineMap] at hxOpen
    rcases hxOpen with ⟨t, htIoo, htx⟩
    let f : ℝ → E := fun r => AffineMap.lineMap A B r
    have htx' : f t = x := by
      simpa [f] using htx
    have ht0 : 0 < t := htIoo.1
    have ht1 : t < 1 := htIoo.2
    have hdistABpos : 0 < dist A B := dist_pos.mpr hAB
    let Xfin : Finset E := hfinite.toFinset
    let bad : Finset ℝ := Xfin.preimage f (AffineMap.lineMap_injective ℝ hAB).injOn
    have hxCarrier : x ∈ α.carrier := by
      exact segment_subset_carrier i hi (openSegment_subset_segment ℝ A B hxOpenAB)
    have hxX : x ∈ α.carrier ∩ F := ⟨hxCarrier, hxF⟩
    have ht_bad : t ∈ bad := by
      apply Finset.mem_preimage.mpr
      have hxfin : x ∈ Xfin := (Set.Finite.mem_toFinset hfinite).2 hxX
      simpa [Xfin, f, htx'] using hxfin
    have finite_radius :
        ∀ C : Finset ℝ, (∀ s ∈ C, s ≠ t) →
          ∀ base : ℝ, 0 < base →
            ∃ ε : ℝ, 0 < ε ∧ ε ≤ base ∧
              ∀ s ∈ C, ε < |s - t| / 3 := by
      intro C
      induction C using Finset.induction with
      | empty =>
        intro hC base hbase
        exact ⟨base, hbase, le_rfl, by simp⟩
      | insert a C ha ih =>
        intro hC base hbase
        have hC' : ∀ s ∈ C, s ≠ t := by
          intro s hs
          exact hC s (Finset.mem_insert.mpr (Or.inr hs))
        obtain ⟨ε, hεpos, hεle, hεsmall⟩ := ih hC' base hbase
        have ha_ne_t : a ≠ t := hC a (Finset.mem_insert_self a C)
        have hdist_pos : 0 < |a - t| / 4 := by
          have habs : 0 < |a - t| := abs_pos.mpr (sub_ne_zero.mpr ha_ne_t)
          positivity
        let ε' : ℝ := min ε (|a - t| / 4)
        have hε'pos : 0 < ε' := lt_min hεpos hdist_pos
        refine ⟨ε', hε'pos, (min_le_left ε (|a - t| / 4)).trans hεle, ?_⟩
        intro s hs
        rw [Finset.mem_insert] at hs
        rcases hs with hs_eq | hsC
        · subst s
          dsimp [ε']
          have hle : min ε (|a - t| / 4) ≤ |a - t| / 4 := min_le_right _ _
          nlinarith [abs_nonneg (a - t)]
        · exact lt_of_le_of_lt (min_le_left ε (|a - t| / 4)) (hεsmall s hsC)
    let base : ℝ := min (min (t / 2) ((1 - t) / 2)) (η / (dist A B + 1) / 2)
    have hbase_pos : 0 < base := by
      dsimp [base]
      have hden_pos : 0 < dist A B + 1 := by positivity
      have hthird : 0 < η / (dist A B + 1) / 2 :=
        half_pos (div_pos hηpos hden_pos)
      exact lt_min (lt_min (half_pos ht0) (half_pos (sub_pos.mpr ht1))) hthird
    let C : Finset ℝ := bad.erase t
    have hC_ne : ∀ s ∈ C, s ≠ t := by
      intro s hs
      exact (Finset.mem_erase.mp hs).1
    obtain ⟨ε, hεpos, hεle_base, hεsmallC⟩ := finite_radius C hC_ne base hbase_pos
    have hε_lt_t : ε < t := by
      have hle : ε ≤ t / 2 := hεle_base.trans (by
        dsimp [base]
        exact (min_le_left _ _).trans (min_le_left _ _))
      linarith
    have htε_lt_one : t + ε < 1 := by
      have hle : ε ≤ (1 - t) / 2 := hεle_base.trans (by
        dsimp [base]
        exact (min_le_left _ _).trans (min_le_right _ _))
      linarith
    have hεdist_lt_η : ε * dist A B < η := by
      have hle : ε ≤ η / (dist A B + 1) / 2 := hεle_base.trans (by
        dsimp [base]
        exact min_le_right _ _)
      have hden_pos : 0 < dist A B + 1 := by positivity
      have hdist_lt_den : dist A B < dist A B + 1 := by linarith
      have hmul_le : ε * dist A B ≤ (η / (dist A B + 1) / 2) * dist A B :=
        mul_le_mul_of_nonneg_right hle dist_nonneg
      have htarget_lt : (η / (dist A B + 1) / 2) * dist A B < η := by
        have hhalf : η / (dist A B + 1) / 2 * dist A B <
            η / (dist A B + 1) * (dist A B + 1) := by
          nlinarith [hηpos, hden_pos, hdist_lt_den, dist_nonneg (x := A) (y := B)]
        rw [div_mul_cancel₀ η (ne_of_gt hden_pos)] at hhalf
        exact hhalf
      exact lt_of_le_of_lt hmul_le htarget_lt
    let u : E := f (t - ε)
    let v : E := f (t + ε)
    have htu0 : 0 < t - ε := by linarith
    have htu1 : t - ε < t := by linarith
    have htv0 : t < t + ε := by linarith
    have htv1 : t + ε < 1 := htε_lt_one
    have hu_open_Ax : u ∈ openSegment ℝ A x := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨(t - ε) / t, ⟨by positivity, by
        rw [div_lt_one (by linarith : 0 < t)]
        exact htu1⟩, ?_⟩
      dsimp [u, f]
      rw [← htx']
      rw [AffineMap.lineMap_lineMap_right]
      field_simp [ne_of_gt ht0]
    have hv_open_xB : v ∈ openSegment ℝ x B := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨ε / (1 - t), ⟨by exact div_pos hεpos (sub_pos.mpr ht1), by
        rw [div_lt_one (by linarith : 0 < 1 - t)]
        linarith⟩, ?_⟩
      dsimp [v, f]
      rw [← htx']
      rw [AffineMap.lineMap_lineMap_left]
      congr 1
      have h1mt_ne : 1 - t ≠ 0 := by linarith
      field_simp [h1mt_ne]
      ring
    have segment_uv_param :
        ∀ {z : E}, z ∈ segment ℝ u v →
          ∃ r : ℝ, r ∈ Set.Icc (t - ε) (t + ε) ∧ z = f r := by
      intro z hz
      rw [segment_eq_image_lineMap] at hz
      rcases hz with ⟨θ, hθ, hzθ⟩
      let r : ℝ := (1 - θ) * (t - ε) + θ * (t + ε)
      refine ⟨r, ?_, ?_⟩
      · dsimp [r]
        constructor <;> nlinarith [hθ.1, hθ.2, hεpos]
      · rw [← hzθ]
        dsimp [u, v, f, r]
        simp [AffineMap.lineMap_apply_module]
        module
    have param_in_bad_of_mem :
        ∀ {r : ℝ}, r ∈ Set.Icc (t - ε) (t + ε) → f r ∈ F → r ∈ bad := by
      intro r hr hrF
      apply Finset.mem_preimage.mpr
      have hr01 : r ∈ Set.Icc (0 : ℝ) 1 := by
        exact ⟨by linarith [hr.1], by linarith [hr.2, htv1]⟩
      have hfr_seg : f r ∈ segment ℝ A B := by
        rw [segment_eq_image_lineMap]
        exact ⟨r, hr01, rfl⟩
      have hfr_carrier : f r ∈ α.carrier :=
        segment_subset_carrier i hi (by simpa [A, B, f] using hfr_seg)
      have hfrX : f r ∈ α.carrier ∩ F := ⟨hfr_carrier, hrF⟩
      exact (Set.Finite.mem_toFinset hfinite).2 hfrX
    have param_eq_t_of_mem :
        ∀ {r : ℝ}, r ∈ Set.Icc (t - ε) (t + ε) → f r ∈ F → r = t := by
      intro r hr hrF
      have hr_bad : r ∈ bad := param_in_bad_of_mem hr hrF
      by_cases hrt : r = t
      · exact hrt
      have hrC : r ∈ C := Finset.mem_erase.mpr ⟨hrt, hr_bad⟩
      have hsmall := hεsmallC r hrC
      have habs_le : |r - t| ≤ ε := by
        rw [abs_le]
        constructor <;> linarith [hr.1, hr.2]
      nlinarith [hsmall, habs_le, hεpos]
    have huU : u ∈ U := by
      apply hηball
      rw [Metric.mem_ball]
      dsimp [u, f]
      rw [← htx']
      rw [dist_lineMap_lineMap, Real.dist_eq]
      have habs : |(t - ε) - t| = ε := by
        rw [abs_of_nonpos (by linarith : (t - ε) - t ≤ 0)]
        ring
      rw [habs]
      exact hεdist_lt_η
    have hvU : v ∈ U := by
      apply hηball
      rw [Metric.mem_ball]
      dsimp [v, f]
      rw [← htx']
      rw [dist_lineMap_lineMap, Real.dist_eq]
      have habs : |(t + ε) - t| = ε := by
        rw [abs_of_nonneg (by linarith : 0 ≤ (t + ε) - t)]
        ring
      rw [habs]
      exact hεdist_lt_η
    have hu_notF : u ∉ F := by
      intro huF
      have hreq := param_eq_t_of_mem (r := t - ε) ⟨le_rfl, by linarith⟩ huF
      linarith
    have hv_notF : v ∉ F := by
      intro hvF
      have hreq := param_eq_t_of_mem (r := t + ε) ⟨by linarith, le_rfl⟩ hvF
      linarith
    have hx_segment_uv : x ∈ segment ℝ u v := by
      rw [segment_eq_image_lineMap]
      refine ⟨(1 : ℝ) / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      · dsimp [u, v, f]
        rw [← htx']
        dsimp [f]
        simp [AffineMap.lineMap_apply_module]
        module
    have hseg_inter : segment ℝ u v ∩ F = ({x} : Set E) := by
      ext z
      constructor
      · intro hz
        rcases hz with ⟨hzseg, hzF⟩
        rcases segment_uv_param hzseg with ⟨r, hr, rfl⟩
        have hrt := param_eq_t_of_mem hr hzF
        simpa [hrt, htx']
      · intro hz
        have hz' : z = x := by simpa using hz
        subst z
        exact ⟨hx_segment_uv, hxF⟩
    exact ⟨u, v, hu_open_Ax, hv_open_xB, ⟨huU, hu_notF⟩, ⟨hvU, hv_notF⟩,
      hx_segment_uv, hseg_inter⟩
  let cutBefore :
      ∀ (i : ℕ), i + 1 < α.vertices.length → E → E :=
    fun i hi x =>
      if h : x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] ∧ x ∈ F then
        Classical.choose (exists_local i hi x h.1 h.2)
      else x
  let cutAfter :
      ∀ (i : ℕ), i + 1 < α.vertices.length → E → E :=
    fun i hi x =>
      if h : x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] ∧ x ∈ F then
        Classical.choose (Classical.choose_spec (exists_local i hi x h.1 h.2))
      else x
  refine ⟨cutBefore, cutAfter, ?_, ?_⟩
  · intro i hi x hxOpen hxF
    have hcond : x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] ∧ x ∈ F :=
      ⟨hxOpen, hxF⟩
    dsimp [cutBefore, cutAfter]
    rw [dif_pos hcond]
    rw [dif_pos hcond]
    rcases (Classical.choose_spec
      (Classical.choose_spec (exists_local i hi x hxOpen hxF))) with
      ⟨hbefore, hafter, hbeforeUF, hafterUF, _hxseg, hseg⟩
    exact ⟨hbefore, hafter, hbeforeUF, hafterUF, hseg⟩
  · intro i hi y hyseg hyF
    have hA_notF :
        α.vertices[i] ∉ F :=
      hverticesAvoid α.vertices[i]
        (List.getElem_mem (l := α.vertices) (n := i) (Nat.lt_of_succ_lt hi))
    have hB_notF :
        α.vertices[i + 1] ∉ F :=
      hverticesAvoid α.vertices[i + 1]
        (List.getElem_mem (l := α.vertices) (n := i + 1) hi)
    have hyOpen : y ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] := by
      refine mem_openSegment_of_ne_left_right (𝕜 := ℝ) ?_ ?_ hyseg
      · intro hy_eq
        exact hA_notF (by simpa [hy_eq] using hyF)
      · intro hy_eq
        exact hB_notF (by simpa [hy_eq] using hyF)
    refine ⟨y, hyOpen, hyF, ?_⟩
    have hcond : y ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] ∧ y ∈ F :=
      ⟨hyOpen, hyF⟩
    dsimp [cutBefore, cutAfter]
    rw [dif_pos hcond]
    rw [dif_pos hcond]
    exact (Classical.choose_spec
      (Classical.choose_spec (exists_local i hi y hyOpen hyF))).2.2.2.2.1
