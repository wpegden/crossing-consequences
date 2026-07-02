import Tablet.EndpointRectangularWireReplacement

open Classical
noncomputable section

set_option maxHeartbeats 800000

-- [TABLET NODE: EndpointUnitDiskLocalReplacement]
lemma EndpointUnitDiskLocalReplacement {ι : Type*} [Fintype ι]
    (a b : ι → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i, dist (a i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hb : ∀ i, dist (b i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hdistinct : Function.Injective (fun x : ι ⊕ ι => Sum.elim a b x))
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hr : 0 < r)
    (hclosed :
      Metric.closedBall z r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let κ := {i : ι // z ∈ openSegment ℝ (a i) (b i)}
    ∃ u v : κ → EuclideanSpace ℝ (Fin 2),
      ∃ Ξ : κ → PolygonalArc,
        (∀ i : κ,
          u i ∈ Metric.sphere z r ∧
            v i ∈ Metric.sphere z r ∧
              u i ∈ openSegment ℝ (a i.1) z ∧
                v i ∈ openSegment ℝ z (b i.1) ∧
                  Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) =
                    segment ℝ (u i) (v i)) ∧
          (∀ i : κ,
            (Ξ i).source = u i ∧
              (Ξ i).target = v i ∧
                (Ξ i).carrier ⊆ Metric.closedBall z r ∧
                  (Ξ i).relativeInterior ⊆ Metric.ball z r) ∧
            (∀ ⦃i j : κ⦄,
              i ≠ j →
                ¬ ∃ m n : ℕ,
                  ∃ (hm : m + 1 < (Ξ i).vertices.length)
                    (hn : n + 1 < (Ξ j).vertices.length),
                    ∃ p q : EuclideanSpace ℝ (Fin 2),
                      p ≠ q ∧
                        segment ℝ p q ⊆
                          segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∩
                            segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1]) ∧
              (∀ ⦃i j k : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                i ≠ j → i ≠ k → j ≠ k →
                  p ∈ (Ξ i).relativeInterior →
                    p ∈ (Ξ j).relativeInterior →
                      p ∈ (Ξ k).relativeInterior → False) ∧
                (∀ ⦃i j : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                  i ≠ j →
                    p ∈ (Ξ i).relativeInterior →
                      p ∈ (Ξ j).relativeInterior →
                        ∃ m n : ℕ,
                          ∃ (hm : m + 1 < (Ξ i).vertices.length)
                            (hn : n + 1 < (Ξ j).vertices.length),
                            p ∈ segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∧
                              p ∈ segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1] ∧
                                ¬ ∃ t : ℝ,
                                  (Ξ j).vertices[n + 1] - (Ξ j).vertices[n] =
                                    t • ((Ξ i).vertices[m + 1] - (Ξ i).vertices[m])) ∧
                  (∀ ⦃i j : κ⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
                    i ≠ j →
                      p ∈ (Ξ i).relativeInterior →
                        p ∈ (Ξ j).relativeInterior →
                          q ∈ (Ξ i).relativeInterior →
                            q ∈ (Ξ j).relativeInterior →
                              p = q) := by
-- BODY
  let κ := {i : ι // z ∈ openSegment ℝ (a i) (b i)}
  change
    ∃ u v : κ → EuclideanSpace ℝ (Fin 2),
      ∃ Ξ : κ → PolygonalArc,
        (∀ i : κ,
          u i ∈ Metric.sphere z r ∧
            v i ∈ Metric.sphere z r ∧
              u i ∈ openSegment ℝ (a i.1) z ∧
                v i ∈ openSegment ℝ z (b i.1) ∧
                  Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) =
                    segment ℝ (u i) (v i)) ∧
          (∀ i : κ,
            (Ξ i).source = u i ∧
              (Ξ i).target = v i ∧
                (Ξ i).carrier ⊆ Metric.closedBall z r ∧
                  (Ξ i).relativeInterior ⊆ Metric.ball z r) ∧
            (∀ ⦃i j : κ⦄,
              i ≠ j →
                ¬ ∃ m n : ℕ,
                  ∃ (hm : m + 1 < (Ξ i).vertices.length)
                    (hn : n + 1 < (Ξ j).vertices.length),
                    ∃ p q : EuclideanSpace ℝ (Fin 2),
                      p ≠ q ∧
                        segment ℝ p q ⊆
                          segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∩
                            segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1]) ∧
              (∀ ⦃i j k : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                i ≠ j → i ≠ k → j ≠ k →
                  p ∈ (Ξ i).relativeInterior →
                    p ∈ (Ξ j).relativeInterior →
                      p ∈ (Ξ k).relativeInterior → False) ∧
                (∀ ⦃i j : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                  i ≠ j →
                    p ∈ (Ξ i).relativeInterior →
                      p ∈ (Ξ j).relativeInterior →
                        ∃ m n : ℕ,
                          ∃ (hm : m + 1 < (Ξ i).vertices.length)
                            (hn : n + 1 < (Ξ j).vertices.length),
                            p ∈ segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∧
                              p ∈ segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1] ∧
                                ¬ ∃ t : ℝ,
                                  (Ξ j).vertices[n + 1] - (Ξ j).vertices[n] =
                                    t • ((Ξ i).vertices[m + 1] - (Ξ i).vertices[m])) ∧
                  (∀ ⦃i j : κ⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
                    i ≠ j →
                      p ∈ (Ξ i).relativeInterior →
                        p ∈ (Ξ j).relativeInterior →
                          q ∈ (Ξ i).relativeInterior →
                            q ∈ (Ξ j).relativeInterior →
                              p = q)
  have hendpoint_ne : ∀ i, a i ≠ b i := by
    intro i h
    have hsum : (Sum.inl i : ι ⊕ ι) = Sum.inr i := by
      apply hdistinct
      simp [h]
    cases hsum
  have ha_outside : ∀ i, r < dist z (a i) := by
    intro i
    have hnot : a i ∉ Metric.closedBall z r := by
      intro hai
      have hball := hclosed hai
      have hdist_lt : dist (a i) (0 : EuclideanSpace ℝ (Fin 2)) < 1 := by
        simpa [Metric.mem_ball] using hball
      linarith [ha i]
    have hnot_le : ¬ dist (a i) z ≤ r := by
      intro hle
      exact hnot (by simpa [Metric.mem_closedBall] using hle)
    have hlt : r < dist (a i) z := lt_of_not_ge hnot_le
    simpa [dist_comm] using hlt
  have hb_outside : ∀ i, r < dist z (b i) := by
    intro i
    have hnot : b i ∉ Metric.closedBall z r := by
      intro hbi
      have hball := hclosed hbi
      have hdist_lt : dist (b i) (0 : EuclideanSpace ℝ (Fin 2)) < 1 := by
        simpa [Metric.mem_ball] using hball
      linarith [hb i]
    have hnot_le : ¬ dist (b i) z ≤ r := by
      intro hle
      exact hnot (by simpa [Metric.mem_closedBall] using hle)
    have hlt : r < dist (b i) z := lt_of_not_ge hnot_le
    simpa [dist_comm] using hlt
  have chord_diameter_oriented :
      ∀ {A B z : EuclideanSpace ℝ (Fin 2)} {ρ : ℝ},
        A ≠ B →
          z ∈ openSegment ℝ A B →
            0 < ρ →
              ρ < dist z A →
                ρ < dist z B →
                  ∃ u v : EuclideanSpace ℝ (Fin 2),
                    u ∈ Metric.sphere z ρ ∧
                      v ∈ Metric.sphere z ρ ∧
                        u ∈ openSegment ℝ A z ∧
                          v ∈ openSegment ℝ z B ∧
                            z ∈ openSegment ℝ u v ∧
                              Metric.closedBall z ρ ∩ segment ℝ A B =
                                segment ℝ u v ∧
                                openSegment ℝ u v ⊆ Metric.ball z ρ := by
    intro A B z ρ hAB hzopen hρpos hρA hρB
    rw [openSegment_eq_image_lineMap] at hzopen
    rcases hzopen with ⟨t, ht, hzt⟩
    subst z
    have dist_lineMap_lineMap_local :
        ∀ c₁ c₂ : ℝ,
          dist (AffineMap.lineMap A B c₁) (AffineMap.lineMap A B c₂) =
            dist c₁ c₂ * dist A B := by
      intro c₁ c₂
      rw [dist_eq_norm, Real.dist_eq, dist_eq_norm]
      have hvec :
          AffineMap.lineMap A B c₁ - AffineMap.lineMap A B c₂ =
            (c₁ - c₂) • (B - A) := by
        apply PiLp.ext
        intro k
        simp [AffineMap.lineMap_apply_module]
        ring
      rw [hvec, norm_smul, Real.norm_eq_abs]
      have hnorm : ‖B - A‖ = ‖A - B‖ := by
        have hneg : B - A = -(A - B) := by
          abel
        rw [hneg, norm_neg]
      rw [hnorm]
    let d : ℝ := dist A B
    have hd_pos : 0 < d := by
      dsimp [d]
      exact dist_pos.mpr hAB
    let ε : ℝ := ρ / d
    have hεpos : 0 < ε := div_pos hρpos hd_pos
    have hε_lt_t : ε < t := by
      dsimp [ε]
      rw [div_lt_iff₀ hd_pos]
      have hdist : dist (AffineMap.lineMap A B t) A = t * dist A B := by
        simpa [Real.dist_eq, abs_of_pos ht.1, mul_comm] using
          dist_lineMap_lineMap_local t 0
      simpa [d, hdist] using hρA
    have hε_lt_one_sub : ε < 1 - t := by
      dsimp [ε]
      rw [div_lt_iff₀ hd_pos]
      have hdist : dist (AffineMap.lineMap A B t) B = (1 - t) * dist A B := by
        calc
          dist (AffineMap.lineMap A B t) B =
              dist (AffineMap.lineMap A B t) (AffineMap.lineMap A B (1 : ℝ)) := by
            rw [AffineMap.lineMap_apply_one]
          _ = (1 - t) * dist A B := by
            rw [dist_lineMap_lineMap_local, Real.dist_eq]
            have habs : |t - 1| = 1 - t := by
              rw [abs_of_neg (sub_neg.mpr ht.2)]
              ring
            rw [habs]
      simpa [d, hdist] using hρB
    let u : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap A B (t - ε)
    let v : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap A B (t + ε)
    have hε_mul_d : ε * d = ρ := by
      dsimp [ε, d]
      exact div_mul_cancel₀ ρ hd_pos.ne'
    have hdist_left_param : dist (t - ε) t = ε := by
      rw [Real.dist_eq]
      have hneg : t - ε - t = -ε := by ring
      rw [hneg, abs_neg, abs_of_pos hεpos]
    have hdist_right_param : dist (t + ε) t = ε := by
      rw [Real.dist_eq]
      ring_nf
      exact abs_of_pos hεpos
    have hu_sphere : u ∈ Metric.sphere (AffineMap.lineMap A B t) ρ := by
      rw [Metric.mem_sphere]
      dsimp [u]
      rw [dist_lineMap_lineMap_local, hdist_left_param, hε_mul_d]
    have hv_sphere : v ∈ Metric.sphere (AffineMap.lineMap A B t) ρ := by
      rw [Metric.mem_sphere]
      dsimp [v]
      rw [dist_lineMap_lineMap_local, hdist_right_param, hε_mul_d]
    have hu_open : u ∈ openSegment ℝ A (AffineMap.lineMap A B t) := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨(t - ε) / t, ?_, ?_⟩
      · constructor
        · exact div_pos (sub_pos.mpr hε_lt_t) ht.1
        · rw [div_lt_one ht.1]
          linarith [hεpos]
      · apply PiLp.ext
        intro k
        simp [u, AffineMap.lineMap_apply_module]
        field_simp [ne_of_gt ht.1]
        ring
    have hv_open : v ∈ openSegment ℝ (AffineMap.lineMap A B t) B := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨ε / (1 - t), ?_, ?_⟩
      · have hden_pos : 0 < 1 - t := by linarith
        constructor
        · exact div_pos hεpos hden_pos
        · rw [div_lt_one hden_pos]
          exact hε_lt_one_sub
      · apply PiLp.ext
        intro k
        simp [v, AffineMap.lineMap_apply_module]
        have hden : 1 - t ≠ 0 := by linarith
        apply (mul_left_cancel₀ hden)
        field_simp [hden]
        ring
    have hz_open_uv : AffineMap.lineMap A B t ∈ openSegment ℝ u v := by
      rw [openSegment_eq_image_lineMap]
      refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
      apply PiLp.ext
      intro k
      simp [u, v, AffineMap.lineMap_apply_module]
      ring
    have hball_u : u ∈ Metric.closedBall (AffineMap.lineMap A B t) ρ := by
      rw [Metric.mem_closedBall]
      exact le_of_eq (by simpa [Metric.mem_sphere] using hu_sphere)
    have hball_v : v ∈ Metric.closedBall (AffineMap.lineMap A B t) ρ := by
      rw [Metric.mem_closedBall]
      exact le_of_eq (by simpa [Metric.mem_sphere] using hv_sphere)
    have hu_seg : u ∈ segment ℝ A B := by
      rw [segment_eq_image_lineMap]
      refine ⟨t - ε, ?_, rfl⟩
      exact ⟨by linarith, by linarith [ht.2, hεpos]⟩
    have hv_seg : v ∈ segment ℝ A B := by
      rw [segment_eq_image_lineMap]
      refine ⟨t + ε, ?_, rfl⟩
      exact ⟨by linarith [ht.1, hεpos], by linarith⟩
    have hsub_uv_ball :
        segment ℝ u v ⊆ Metric.closedBall (AffineMap.lineMap A B t) ρ :=
      (convex_closedBall (AffineMap.lineMap A B t) ρ).segment_subset hball_u hball_v
    have hsub_uv_seg : segment ℝ u v ⊆ segment ℝ A B :=
      (convex_segment A B).segment_subset hu_seg hv_seg
    have hinter :
        Metric.closedBall (AffineMap.lineMap A B t) ρ ∩ segment ℝ A B =
          segment ℝ u v := by
      apply Set.Subset.antisymm
      · rintro y ⟨hyball, hyseg⟩
        rw [segment_eq_image_lineMap] at hyseg
        rcases hyseg with ⟨s, hs, rfl⟩
        rw [segment_eq_image_lineMap]
        have hdist_le : dist s t ≤ ε := by
          rw [le_div_iff₀ hd_pos]
          have h := hyball
          rw [Metric.mem_closedBall, dist_lineMap_lineMap_local] at h
          simpa [ε, d, mul_comm] using h
        have habs : |s - t| ≤ ε := by
          simpa [Real.dist_eq] using hdist_le
        have hbounds := abs_sub_le_iff.mp habs
        have hs_lower : t - ε ≤ s := by linarith
        have hs_upper : s ≤ t + ε := by linarith
        let lam : ℝ := (s - (t - ε)) / (2 * ε)
        refine ⟨lam, ?_, ?_⟩
        · have hden_pos : 0 < 2 * ε := by positivity
          constructor
          · exact div_nonneg (sub_nonneg.mpr hs_lower) hden_pos.le
          · rw [div_le_iff₀ hden_pos]
            linarith
        · apply PiLp.ext
          intro k
          simp [lam, u, v, AffineMap.lineMap_apply_module]
          field_simp [hεpos.ne']
          ring
      · intro y hy
        exact ⟨hsub_uv_ball hy, hsub_uv_seg hy⟩
    have hopen_uv_ball :
        openSegment ℝ u v ⊆ Metric.ball (AffineMap.lineMap A B t) ρ := by
      intro y hy
      rw [openSegment_eq_image_lineMap] at hy
      rcases hy with ⟨s, hs, rfl⟩
      have hline :
          AffineMap.lineMap u v s =
            AffineMap.lineMap A B (t - ε + s * (2 * ε)) := by
        apply PiLp.ext
        intro k
        simp [u, v, AffineMap.lineMap_apply_module]
        ring
      rw [Metric.mem_ball, hline, dist_lineMap_lineMap_local]
      have hdist_param : dist (t - ε + s * (2 * ε)) t < ε := by
        rw [Real.dist_eq]
        have hdiff : t - ε + s * (2 * ε) - t = ε * (2 * s - 1) := by ring
        rw [hdiff, abs_mul, abs_of_pos hεpos]
        have habs : |2 * s - 1| < 1 := by
          rw [abs_lt]
          constructor <;> linarith [hs.1, hs.2]
        nlinarith [hεpos, abs_nonneg (2 * s - 1), habs]
      have hdist_scaled :
          dist (t - ε + s * (2 * ε)) t * dist A B < ε * d :=
        mul_lt_mul_of_pos_right hdist_param hd_pos
      simpa [d, hε_mul_d] using hdist_scaled
    exact ⟨u, v, hu_sphere, hv_sphere, hu_open, hv_open, hz_open_uv, hinter,
      hopen_uv_ball⟩
  have hdiameter :
      ∀ i : κ,
        ∃ u v : EuclideanSpace ℝ (Fin 2),
          u ∈ Metric.sphere z r ∧
            v ∈ Metric.sphere z r ∧
              u ∈ openSegment ℝ (a i.1) z ∧
                v ∈ openSegment ℝ z (b i.1) ∧
                  z ∈ openSegment ℝ u v ∧
                    Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) =
                      segment ℝ u v ∧
                      openSegment ℝ u v ⊆ Metric.ball z r := by
    intro i
    exact chord_diameter_oriented (hendpoint_ne i.1) i.2 hr
      (ha_outside i.1) (hb_outside i.1)
  choose u v huv using hdiameter
  refine ⟨u, v, ?_⟩
  have huv_u_sphere : ∀ i : κ, u i ∈ Metric.sphere z r := fun i => (huv i).1
  have huv_v_sphere : ∀ i : κ, v i ∈ Metric.sphere z r := fun i => (huv i).2.1
  have huv_left_open : ∀ i : κ, u i ∈ openSegment ℝ (a i.1) z :=
    fun i => (huv i).2.2.1
  have huv_right_open : ∀ i : κ, v i ∈ openSegment ℝ z (b i.1) :=
    fun i => (huv i).2.2.2.1
  have huv_center_open : ∀ i : κ, z ∈ openSegment ℝ (u i) (v i) :=
    fun i => (huv i).2.2.2.2.1
  have huv_inter :
      ∀ i : κ,
        Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) =
          segment ℝ (u i) (v i) :=
    fun i => (huv i).2.2.2.2.2.1
  have huv_open_ball : ∀ i : κ, openSegment ℝ (u i) (v i) ⊆ Metric.ball z r :=
    fun i => (huv i).2.2.2.2.2.2
  have huv_boundary :
      ∀ i : κ,
        u i ∈ Metric.sphere z r ∧
          v i ∈ Metric.sphere z r ∧
            u i ∈ openSegment ℝ (a i.1) z ∧
              v i ∈ openSegment ℝ z (b i.1) ∧
                Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) =
                  segment ℝ (u i) (v i) := by
    intro i
    exact ⟨huv_u_sphere i, huv_v_sphere i, huv_left_open i,
      huv_right_open i, huv_inter i⟩
  have hu_closed : ∀ i : κ, u i ∈ Metric.closedBall z r := by
    intro i
    rw [Metric.mem_closedBall]
    exact le_of_eq (by simpa [Metric.mem_sphere] using huv_u_sphere i)
  have hv_closed : ∀ i : κ, v i ∈ Metric.closedBall z r := by
    intro i
    rw [Metric.mem_closedBall]
    exact le_of_eq (by simpa [Metric.mem_sphere] using huv_v_sphere i)
  have huv_ne : ∀ i : κ, u i ≠ v i := by
    intro i hsame
    have hz_inter : z ∈ Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) := by
      constructor
      · exact Metric.mem_closedBall_self hr.le
      · exact openSegment_subset_segment ℝ (a i.1) (b i.1) i.2
    have hz_uv : z ∈ segment ℝ (u i) (v i) := by
      simpa [huv_inter i] using hz_inter
    have hzu : z = u i := by
      simpa [hsame] using hz_uv
    have hdist : dist (u i) z = r := by
      simpa [Metric.mem_sphere] using huv_u_sphere i
    have hdist0 : dist (u i) z = 0 := by
      simp [← hzu]
    linarith
  by_cases hκsmall : Fintype.card κ ≤ 1
  · haveI : Subsingleton κ := Fintype.card_le_one_iff_subsingleton.mp hκsmall
    have hstraight :
        ∀ i : κ,
          ∃ Γ : PolygonalArc,
            Γ.source = u i ∧
              Γ.target = v i ∧
                Γ.carrier = segment ℝ (u i) (v i) ∧
                  Γ.relativeInterior = openSegment ℝ (u i) (v i) := by
      intro i
      exact StraightSegmentPolygonalArc (u i) (v i) (huv_ne i)
    choose Ξ hΞ using hstraight
    refine ⟨Ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact huv_boundary
    · intro i
      rcases hΞ i with ⟨hsource, htarget, hcarrier, hinterior⟩
      refine ⟨hsource, htarget, ?_, ?_⟩
      · intro p hp
        have hpseg : p ∈ segment ℝ (u i) (v i) := by
          simpa [hcarrier] using hp
        have hp_inter : p ∈ Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) := by
          simpa [huv_inter i] using hpseg
        exact hp_inter.1
      · intro p hp
        have hpopen : p ∈ openSegment ℝ (u i) (v i) := by
          simpa [hinterior] using hp
        exact huv_open_ball i hpopen
    · intro i j hij
      exfalso
      exact hij (Subsingleton.elim i j)
    · intro i j k p hij _ _ _ _ _
      exact (hij (Subsingleton.elim i j)).elim
    · intro i j p hij _ _
      exact (hij (Subsingleton.elim i j)).elim
    · intro i j p q hij _ _ _ _
      exact (hij (Subsingleton.elim i j)).elim
  ·
    -- Non-small families require the paper's geometric rectangle: choose a
    -- coordinate frame whose vertical axis avoids all incident chord directions,
    -- put the rectangle side points on the actual segments `u i -- v i`, apply
    -- `EndpointRectangularWireReplacement`, and splice the resulting wire with
    -- the orientation determined by `u i` and `v i`.  The previous arbitrary
    -- finite-real model is intentionally not used here; its side points need not
    -- lie on the incident chord.
    let point : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x y => WithLp.toLp 2 (fun k : Fin 2 => if k = 0 then x else y)
    have slope_rectangular_side_data :
        ∀ (m : κ → ℝ) (δ : ℝ), Function.Injective m → 0 < δ →
          ∃ ε H : ℝ,
            ∃ L R : κ → EuclideanSpace ℝ (Fin 2),
              0 < ε ∧
                ε < δ ∧
                  0 < H ∧
                    (∀ i, (L i) 0 = -ε) ∧
                      (∀ i, (R i) 0 = ε) ∧
                        (∀ i, (L i) 1 = -(m i * ε)) ∧
                          (∀ i, (R i) 1 = m i * ε) ∧
                            (∀ i, |(L i) 1| < H) ∧
                              (∀ i, |(R i) 1| < H) ∧
                                Function.Injective L ∧
                                  Function.Injective R ∧
                                    (∀ i j,
                                      (L i) 1 < (L j) 1 ↔ (R j) 1 < (R i) 1) ∧
                                      ({p : EuclideanSpace ℝ (Fin 2) |
                                        -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} ⊆
                                          Metric.ball
                                            (0 : EuclideanSpace ℝ (Fin 2)) r) := by
      intro m δ hm hδ
      let C : ℝ := (∑ i : κ, |m i|) + 1
      have hCpos : 0 < C := by
        have hsum_nonneg : 0 ≤ ∑ i : κ, |m i| := by
          exact Finset.sum_nonneg (fun i _ => abs_nonneg (m i))
        dsimp [C]
        linarith
      have hCge1 : 1 ≤ C := by
        have hsum_nonneg : 0 ≤ ∑ i : κ, |m i| := by
          exact Finset.sum_nonneg (fun i _ => abs_nonneg (m i))
        dsimp [C]
        linarith
      have hm_bound : ∀ i, |m i| < C := by
        intro i
        have hle_sum : |m i| ≤ ∑ j : κ, |m j| := by
          exact Finset.single_le_sum (fun j _ => abs_nonneg (m j)) (by simp)
        dsimp [C]
        linarith
      let ε₀ : ℝ := r / (2 * (C + 1))
      let ε : ℝ := min ε₀ (δ / 2)
      let H : ℝ := C * ε
      have hden_pos : 0 < 2 * (C + 1) := by positivity
      have hε₀pos : 0 < ε₀ := by
        dsimp [ε₀]
        exact div_pos hr hden_pos
      have hεpos : 0 < ε := by
        dsimp [ε]
        exact lt_min hε₀pos (by linarith)
      have hε_le_base : ε ≤ ε₀ := by
        dsimp [ε]
        exact min_le_left _ _
      have hε_ltδ : ε < δ := by
        have hε_le_half : ε ≤ δ / 2 := by
          dsimp [ε]
          exact min_le_right _ _
        linarith
      have hHpos : 0 < H := by
        dsimp [H]
        positivity
      let L : κ → EuclideanSpace ℝ (Fin 2) := fun i => point (-ε) (-(m i * ε))
      let R : κ → EuclideanSpace ℝ (Fin 2) := fun i => point ε (m i * ε)
      refine ⟨ε, H, L, R, hεpos, hε_ltδ, hHpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        simp [L, point]
      · intro i
        simp [R, point]
      · intro i
        simp [L, point]
      · intro i
        simp [R, point]
      · intro i
        have hmul : |m i * ε| < C * ε := by
          rw [abs_mul, abs_of_pos hεpos]
          exact mul_lt_mul_of_pos_right (hm_bound i) hεpos
        simpa [L, H, point, abs_neg] using hmul
      · intro i
        have hmul : |m i * ε| < C * ε := by
          rw [abs_mul, abs_of_pos hεpos]
          exact mul_lt_mul_of_pos_right (hm_bound i) hεpos
        simpa [R, H, point] using hmul
      · intro i j hij
        apply hm
        have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hij
        have hy' : -(m i * ε) = -(m j * ε) := by
          simpa [L, point] using hy
        have hmul : m i * ε = m j * ε := by linarith
        exact mul_right_cancel₀ hεpos.ne' hmul
      · intro i j hij
        apply hm
        have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hij
        have hmul : m i * ε = m j * ε := by
          simpa [R, point] using hy
        exact mul_right_cancel₀ hεpos.ne' hmul
      · intro i j
        simp [L, R, point]
      · intro p hp
        rcases hp with ⟨hx_low, hx_high, hy_low, hy_high⟩
        rw [Metric.mem_ball, dist_zero_right]
        have hx_abs : |p 0| ≤ ε := by
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hy_abs : |p 1| ≤ H := by
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hx_sq : (p 0) ^ 2 ≤ ε ^ 2 := by
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hεpos.le] using hx_abs)
        have hy_sq : (p 1) ^ 2 ≤ H ^ 2 := by
          exact sq_le_sq.mpr (by simpa [abs_of_nonneg hHpos.le] using hy_abs)
        have hnormsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) p
        have hnormsq' : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
          simpa [EuclideanSpace, Fin.sum_univ_two, sq, Real.norm_eq_abs] using hnormsq
        have hCeps_le : (C + 1) * ε ≤ r / 2 := by
          have hC1_nonneg : 0 ≤ C + 1 := by linarith [hCpos]
          calc
            (C + 1) * ε ≤ (C + 1) * ε₀ := by
              exact mul_le_mul_of_nonneg_left hε_le_base hC1_nonneg
            _ = r / 2 := by
              dsimp [ε₀]
              field_simp [ne_of_gt hden_pos]
        have hsum_bound : ε ^ 2 + H ^ 2 ≤ ((C + 1) * ε) ^ 2 := by
          have hCnonneg : 0 ≤ C := le_of_lt hCpos
          dsimp [H]
          nlinarith [hCnonneg, hεpos]
        have hnorm_sq_le : ‖p‖ ^ 2 ≤ ((C + 1) * ε) ^ 2 := by
          rw [hnormsq']
          nlinarith
        have hr_sq_pos : 0 < r ^ 2 := sq_pos_of_pos hr
        have hhalf_sq_lt : ((C + 1) * ε) ^ 2 < r ^ 2 := by
          have hCeps_nonneg : 0 ≤ (C + 1) * ε := by positivity
          have hCeps_lt_r : (C + 1) * ε < r := by
            linarith [hCeps_le, hr]
          nlinarith [hCeps_nonneg, hCeps_lt_r, hr]
        have hnorm_sq_lt : ‖p‖ ^ 2 < r ^ 2 := lt_of_le_of_lt hnorm_sq_le hhalf_sq_lt
        have habs : |‖p‖| < |r| := sq_lt_sq.mp hnorm_sq_lt
        simpa [abs_of_nonneg (norm_nonneg p), abs_of_pos hr] using habs
    have chord_slope_frame :
        ∃ toWorld : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
          ∃ m : κ → ℝ,
            Function.Injective m ∧
              toWorld (0 : EuclideanSpace ℝ (Fin 2)) = z ∧
                (∀ p : EuclideanSpace ℝ (Fin 2),
                  p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r →
                    toWorld p ∈ Metric.ball z r) ∧
                  (∀ p : EuclideanSpace ℝ (Fin 2),
                    p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r →
                      toWorld p ∈ Metric.closedBall z r) ∧
                    (∀ x y : EuclideanSpace ℝ (Fin 2),
                      toWorld '' segment ℝ x y =
                        segment ℝ (toWorld x) (toWorld y)) ∧
                      (∀ x y : EuclideanSpace ℝ (Fin 2),
                        toWorld '' openSegment ℝ x y =
                          openSegment ℝ (toWorld x) (toWorld y)) ∧
                        (∀ i : κ,
                          ∃ α β : ℝ,
                            0 < α ∧
                              0 < β ∧
                                ((u i = toWorld (point (-α) (-(m i * α))) ∧
                                    v i = toWorld (point β (m i * β))) ∨
                                  (u i = toWorld (point β (m i * β)) ∧
                                    v i = toWorld (point (-α) (-(m i * α)))))) := by
      let direction : κ → EuclideanSpace ℝ (Fin 2) := fun i => v i - z
      have hv_ne_z : ∀ i : κ, v i ≠ z := by
        intro i hvz
        have hv_open : v i ∈ openSegment ℝ (u i) (v i) := by
          simpa [hvz] using huv_center_open i
        have huv_eq : u i = v i :=
          (right_mem_openSegment_iff (𝕜 := ℝ) (x := u i) (y := v i)).1 hv_open
        exact huv_ne i huv_eq
      have hdirection_ne : ∀ i : κ, direction i ≠ 0 := by
        intro i hdir
        exact hv_ne_z i (sub_eq_zero.mp (by simpa [direction] using hdir))
      let badSlope : κ → ℝ :=
        fun i =>
          if h : (direction i) 0 = 0 then 0 else (direction i) 1 / (direction i) 0
      obtain ⟨t, ht_bad⟩ :=
        Finset.exists_notMem ((Finset.univ.image badSlope) : Finset ℝ)
      have hdenom_ne :
          ∀ i : κ, (direction i) 1 - t * (direction i) 0 ≠ 0 := by
        intro i hzero
        by_cases hx : (direction i) 0 = 0
        · have hy : (direction i) 1 = 0 := by
            simpa [hx] using hzero
          have hdir_zero : direction i = 0 := by
            apply PiLp.ext
            intro k
            fin_cases k
            · exact hx
            · exact hy
          exact hdirection_ne i hdir_zero
        · have ht_eq : t = (direction i) 1 / (direction i) 0 := by
            field_simp [hx]
            nlinarith
          have hmem : badSlope i ∈ (Finset.univ.image badSlope : Finset ℝ) := by
            exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
          exact ht_bad (by simpa [badSlope, hx, ht_eq] using hmem)
      let s : ℝ := (|t| + 2)⁻¹
      have hden_pos : 0 < |t| + 2 := by positivity
      have hs_pos : 0 < s := by
        dsimp [s]
        exact inv_pos.mpr hden_pos
      let frameLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun p => point (s * p 1) (s * (p 0 + t * p 1))
          map_add' := by
            intro p q
            apply PiLp.ext
            intro k
            fin_cases k <;> simp [point]
            all_goals ring
          map_smul' := by
            intro c p
            apply PiLp.ext
            intro k
            fin_cases k <;> simp [point]
            all_goals ring }
      have hframe_nonexpansive :
          ∀ p : EuclideanSpace ℝ (Fin 2), ‖frameLin p‖ ≤ ‖p‖ := by
        intro p
        have hp0 : |p 0| ≤ ‖p‖ := by
          have hnormsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) p
          have hnormsq' : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
            simpa [EuclideanSpace, Fin.sum_univ_two, sq, Real.norm_eq_abs] using hnormsq
          have hsq : (p 0) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_nonneg (p 1)]
          have h := sq_le_sq.mp hsq
          simpa [abs_of_nonneg (norm_nonneg p)] using h
        have hp1 : |p 1| ≤ ‖p‖ := by
          have hnormsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) p
          have hnormsq' : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
            simpa [EuclideanSpace, Fin.sum_univ_two, sq, Real.norm_eq_abs] using hnormsq
          have hsq : (p 1) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith [sq_nonneg (p 0)]
          have h := sq_le_sq.mp hsq
          simpa [abs_of_nonneg (norm_nonneg p)] using h
        have hnorm_le_sum :
            ‖frameLin p‖ ≤ |(frameLin p) 0| + |(frameLin p) 1| := by
          let q : EuclideanSpace ℝ (Fin 2) := frameLin p
          have hnormsq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) q
          have hnormsq' : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
            simpa [EuclideanSpace, Fin.sum_univ_two, sq, Real.norm_eq_abs] using hnormsq
          have hsq : ‖q‖ ^ 2 ≤ (|q 0| + |q 1|) ^ 2 := by
            rw [hnormsq']
            have h0sq : |q 0| ^ 2 = (q 0) ^ 2 := by rw [sq_abs]
            have h1sq : |q 1| ^ 2 = (q 1) ^ 2 := by rw [sq_abs]
            nlinarith [sq_nonneg (|q 0|), sq_nonneg (|q 1|),
              abs_nonneg (q 0), abs_nonneg (q 1), h0sq, h1sq]
          have h := sq_le_sq.mp hsq
          have habs_sum : |(|q 0| + |q 1|)| = |q 0| + |q 1| :=
            abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
          simpa [q, abs_of_nonneg (norm_nonneg q), habs_sum] using h
        have hsum_le : |(frameLin p) 0| + |(frameLin p) 1| ≤ ‖p‖ := by
          have hs_nonneg : 0 ≤ s := le_of_lt hs_pos
          have h₁ : |s * p 1| = s * |p 1| := by
            rw [abs_mul, abs_of_nonneg hs_nonneg]
          have h₂ : |s * (p 0 + t * p 1)| = s * |p 0 + t * p 1| := by
            rw [abs_mul, abs_of_nonneg hs_nonneg]
          have habs_add : |p 0 + t * p 1| ≤ |p 0| + |t| * |p 1| := by
            calc
              |p 0 + t * p 1| ≤ |p 0| + |t * p 1| := abs_add_le _ _
              _ = |p 0| + |t| * |p 1| := by rw [abs_mul]
          have hinner :
              |p 1| + |p 0 + t * p 1| ≤ (|t| + 2) * ‖p‖ := by
            calc
              |p 1| + |p 0 + t * p 1| ≤
                  |p 1| + (|p 0| + |t| * |p 1|) := by
                exact add_le_add (le_refl _) habs_add
              _ ≤ ‖p‖ + (‖p‖ + |t| * ‖p‖) := by
                exact add_le_add hp1
                  (add_le_add hp0 (mul_le_mul_of_nonneg_left hp1 (abs_nonneg t)))
              _ = (|t| + 2) * ‖p‖ := by ring
          have hmain :
              s * |p 1| + s * |p 0 + t * p 1| ≤
                s * ((|t| + 2) * ‖p‖) := by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left hinner hs_nonneg
          have hsden : s * (|t| + 2) = 1 := by
            dsimp [s]
            exact inv_mul_cancel₀ (ne_of_gt hden_pos)
          have htarget : s * ((|t| + 2) * ‖p‖) = ‖p‖ := by
            rw [← mul_assoc, hsden, one_mul]
          calc
            |(frameLin p) 0| + |(frameLin p) 1| =
                |s * p 1| + |s * (p 0 + t * p 1)| := by
              simp [frameLin, point]
            _ = s * |p 1| + s * |p 0 + t * p 1| := by
              rw [h₁, h₂]
            _ ≤ ‖p‖ := hmain.trans_eq htarget
        exact hnorm_le_sum.trans hsum_le
      let frame : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) :=
        { toFun := fun p => z + frameLin p
          linear := frameLin
          map_vadd' := by
            intro p q
            simp [vadd_eq_add]
            abel }
      let toWorld : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun p => frame p
      let m : κ → ℝ := fun i => (direction i) 0 / ((direction i) 1 - t * (direction i) 0)
      have hm_inj : Function.Injective m := by
        -- The remaining point is the paper's unit-circle chord separation:
        -- equal values of this true slope make the two chord directions
        -- parallel in the chosen frame, hence put three distinct labelled
        -- unit-circle endpoints on one affine line.
        sorry
      refine ⟨toWorld, m, hm_inj, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · apply PiLp.ext
        intro k
        simp [toWorld, frame, frameLin, point]
      · intro p hp
        rw [Metric.mem_ball] at hp ⊢
        have hp_norm : ‖p‖ < r := by
          simpa [dist_zero_right] using hp
        have hdist : dist (toWorld p) z = ‖frameLin p‖ := by
          rw [dist_eq_norm]
          congr 1
          apply PiLp.ext
          intro k
          simp [toWorld, frame]
        rw [hdist]
        exact lt_of_le_of_lt (hframe_nonexpansive p) hp_norm
      · intro p hp
        rw [Metric.mem_closedBall] at hp ⊢
        have hp_norm : ‖p‖ ≤ r := by
          simpa [dist_zero_right] using hp
        have hdist : dist (toWorld p) z = ‖frameLin p‖ := by
          rw [dist_eq_norm]
          congr 1
          apply PiLp.ext
          intro k
          simp [toWorld, frame]
        rw [hdist]
        exact le_trans (hframe_nonexpansive p) hp_norm
      · intro x y
        simpa [toWorld] using image_segment ℝ frame x y
      · intro x y
        simpa [toWorld] using image_openSegment ℝ frame x y
      ·
        -- With `hdenom_ne`, each selected chord has a nonvertical true
        -- coordinate direction.  One now extracts the signs of the first
        -- coordinates of `u i - z` and `v i - z` from `huv_center_open i`;
        -- those signs give the positive `α, β` and decide whether the
        -- displayed orientation is forward or reversed.
        sorry
    obtain ⟨toWorld, m, hm_inj, hframe_zero, hframe_ball, hframe_closedBall,
      hframe_segment, hframe_openSegment, hframe_chords⟩ := chord_slope_frame
    choose α β hαβ using hframe_chords
    have hα_pos : ∀ i : κ, 0 < α i := fun i => (hαβ i).1
    have hβ_pos : ∀ i : κ, 0 < β i := fun i => (hαβ i).2.1
    have hframe_orient :
        ∀ i : κ,
          (u i = toWorld (point (-(α i)) (-(m i * α i))) ∧
              v i = toWorld (point (β i) (m i * β i))) ∨
            (u i = toWorld (point (β i) (m i * β i)) ∧
              v i = toWorld (point (-(α i)) (-(m i * α i)))) :=
      fun i => (hαβ i).2.2
    have hκ_nonempty : Nonempty κ := by
      rw [← Fintype.card_pos_iff]
      by_contra hnot
      have hle0 : Fintype.card κ ≤ 0 := Nat.le_of_not_gt hnot
      exact hκsmall (hle0.trans (Nat.zero_le 1))
    letI : Nonempty κ := hκ_nonempty
    let margin : κ → ℝ := fun i => min (α i) (β i)
    have hmargin_pos : ∀ i : κ, 0 < margin i := by
      intro i
      exact lt_min (hα_pos i) (hβ_pos i)
    have huniv_nonempty : (Finset.univ : Finset κ).Nonempty := Finset.univ_nonempty
    have hinf_margin_pos : 0 < Finset.univ.inf' huniv_nonempty margin := by
      rw [Finset.lt_inf'_iff]
      intro i _
      exact hmargin_pos i
    let δ : ℝ := (Finset.univ.inf' huniv_nonempty margin) / 2
    have hδpos : 0 < δ := by
      dsimp [δ]
      linarith
    have hδlt_margin : ∀ i : κ, δ < margin i := by
      intro i
      have hhalf_lt_inf : δ < Finset.univ.inf' huniv_nonempty margin := by
        dsimp [δ]
        linarith
      exact lt_of_lt_of_le hhalf_lt_inf (Finset.inf'_le margin (by simp))
    have hδlt : ∀ i : κ, δ < α i ∧ δ < β i := by
      intro i
      have hlt := hδlt_margin i
      exact ⟨lt_of_lt_of_le hlt (min_le_left _ _),
        lt_of_lt_of_le hlt (min_le_right _ _)⟩
    obtain ⟨ε, H, L, R, hε, hεδ, hH, hLx, hRx, hLy_eq, hRy_eq,
      hLy, hRy, hLinj, hRinj, horder, hrect_ball0⟩ :=
        slope_rectangular_side_data m δ hm_inj hδpos
    have hL_rect :
        ∀ i : κ,
          L i ∈
            {p : EuclideanSpace ℝ (Fin 2) |
              -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} := by
      intro i
      have hy := abs_lt.mp (hLy i)
      exact ⟨by linarith [hLx i], by linarith [hLx i, hε], by linarith, by linarith⟩
    have hR_rect :
        ∀ i : κ,
          R i ∈
            {p : EuclideanSpace ℝ (Fin 2) |
              -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} := by
      intro i
      have hy := abs_lt.mp (hRy i)
      exact ⟨by linarith [hRx i, hε], by linarith [hRx i], by linarith, by linarith⟩
    have hL_ball0 : ∀ i : κ, L i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
      fun i => hrect_ball0 (hL_rect i)
    have hR_ball0 : ∀ i : κ, R i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r :=
      fun i => hrect_ball0 (hR_rect i)
    have hL_world_ball : ∀ i : κ, toWorld (L i) ∈ Metric.ball z r :=
      fun i => hframe_ball (L i) (hL_ball0 i)
    have hR_world_ball : ∀ i : κ, toWorld (R i) ∈ Metric.ball z r :=
      fun i => hframe_ball (R i) (hR_ball0 i)
    have point_on_slope_open :
        ∀ {m α β τ : ℝ},
          0 < α →
            0 < β →
              -α < τ →
                τ < β →
                  point τ (m * τ) ∈
                    openSegment ℝ (point (-α) (m * (-α))) (point β (m * β)) := by
      intro m α β τ hα hβ hleft hright
      rw [openSegment_eq_image_lineMap]
      refine ⟨(τ + α) / (α + β), ?_, ?_⟩
      · have hden : 0 < α + β := by linarith
        constructor
        · exact div_pos (by linarith) hden
        · rw [div_lt_one hden]
          linarith
      · apply PiLp.ext
        intro k
        fin_cases k
        · simp [point, AffineMap.lineMap_apply_module]
          field_simp [ne_of_gt (by linarith : 0 < α + β)]
          ring
        · simp [point, AffineMap.lineMap_apply_module]
          field_simp [ne_of_gt (by linarith : 0 < α + β)]
          ring
    have hside_open_standard :
        ∀ i : κ,
          L i ∈
              openSegment ℝ (point (-(α i)) (-(m i * α i)))
                (point (β i) (m i * β i)) ∧
            R i ∈
              openSegment ℝ (point (-(α i)) (-(m i * α i)))
                (point (β i) (m i * β i)) := by
      intro i
      have hε_lt_α : ε < α i := lt_trans hεδ (hδlt i).1
      have hε_lt_β : ε < β i := lt_trans hεδ (hδlt i).2
      constructor
      · have h :=
          point_on_slope_open (m := m i) (α := α i) (β := β i) (τ := -ε)
            (hα_pos i) (hβ_pos i) (by linarith) (by linarith [hβ_pos i, hε])
        have hLeq : L i = point (-ε) (-(m i * ε)) := by
          apply PiLp.ext
          intro k
          fin_cases k
          · simpa [point] using hLx i
          · simpa [point] using hLy_eq i
        simpa [hLeq, mul_neg] using h
      · have h :=
          point_on_slope_open (m := m i) (α := α i) (β := β i) (τ := ε)
            (hα_pos i) (hβ_pos i) (by linarith [hα_pos i, hε]) (by linarith)
        have hReq : R i = point ε (m i * ε) := by
          apply PiLp.ext
          intro k
          fin_cases k
          · simpa [point] using hRx i
          · simpa [point] using hRy_eq i
        simpa [hReq] using h
    have hside_world_open :
        ∀ i : κ,
          toWorld (L i) ∈ openSegment ℝ (u i) (v i) ∧
            toWorld (R i) ∈ openSegment ℝ (u i) (v i) := by
      intro i
      rcases hframe_orient i with hforward | hreverse
      · rcases hforward with ⟨hu, hv⟩
        constructor
        · have himage :
              toWorld (L i) ∈
                toWorld ''
                  openSegment ℝ (point (-(α i)) (-(m i * α i)))
                    (point (β i) (m i * β i)) := by
            exact ⟨L i, (hside_open_standard i).1, rfl⟩
          rw [hframe_openSegment] at himage
          simpa [hu, hv] using himage
        · have himage :
              toWorld (R i) ∈
                toWorld ''
                  openSegment ℝ (point (-(α i)) (-(m i * α i)))
                    (point (β i) (m i * β i)) := by
            exact ⟨R i, (hside_open_standard i).2, rfl⟩
          rw [hframe_openSegment] at himage
          simpa [hu, hv] using himage
      · rcases hreverse with ⟨hu, hv⟩
        constructor
        · have himage :
              toWorld (L i) ∈
                toWorld ''
                  openSegment ℝ (point (-(α i)) (-(m i * α i)))
                    (point (β i) (m i * β i)) := by
            exact ⟨L i, (hside_open_standard i).1, rfl⟩
          rw [hframe_openSegment] at himage
          simpa [hu, hv, openSegment_symm] using himage
        · have himage :
              toWorld (R i) ∈
                toWorld ''
                  openSegment ℝ (point (-(α i)) (-(m i * α i)))
                    (point (β i) (m i * β i)) := by
            exact ⟨R i, (hside_open_standard i).2, rfl⟩
          rw [hframe_openSegment] at himage
          simpa [hu, hv, openSegment_symm] using himage
    have hside_world_chord :
        ∀ i : κ,
          toWorld (L i) ∈
              Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) ∧
            toWorld (R i) ∈
              Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) := by
      intro i
      constructor
      · rw [huv_inter i]
        exact openSegment_subset_segment ℝ (u i) (v i) (hside_world_open i).1
      · rw [huv_inter i]
        exact openSegment_subset_segment ℝ (u i) (v i) (hside_world_open i).2
    obtain ⟨M, Γ, hM_inj, hM_coord, hM_order, hΓ_basic, hΓ_noShared,
      hΓ_noTriple, hΓ_transverse, hΓ_unique⟩ :=
        EndpointRectangularWireReplacement ε H L R hε hH hLx hRx hLy hRy
          hLinj hRinj horder
    have hΓ_carrier_ball0 :
        ∀ i : κ, (Γ i).carrier ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      intro i p hp
      exact hrect_ball0 ((hΓ_basic i).2.2.2.1 hp)
    have hΓ_relative_ball0 :
        ∀ i : κ, (Γ i).relativeInterior ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      intro i p hp
      have hopen := (hΓ_basic i).2.2.2.2 hp
      exact hrect_ball0
        ⟨le_of_lt hopen.1, le_of_lt hopen.2.1,
          le_of_lt hopen.2.2.1, le_of_lt hopen.2.2.2⟩
    have chord_dependent_rectangular_splice :
      ∃ Ξ : κ → PolygonalArc,
        (∀ i : κ,
          (Ξ i).source = u i ∧
            (Ξ i).target = v i ∧
              (Ξ i).carrier ⊆ Metric.closedBall z r ∧
                (Ξ i).relativeInterior ⊆ Metric.ball z r) ∧
          (∀ ⦃i j : κ⦄,
            i ≠ j →
              ¬ ∃ m n : ℕ,
                ∃ (hm : m + 1 < (Ξ i).vertices.length)
                  (hn : n + 1 < (Ξ j).vertices.length),
                  ∃ p q : EuclideanSpace ℝ (Fin 2),
                    p ≠ q ∧
                      segment ℝ p q ⊆
                        segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∩
                          segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1]) ∧
            (∀ ⦃i j k : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
              i ≠ j → i ≠ k → j ≠ k →
                p ∈ (Ξ i).relativeInterior →
                  p ∈ (Ξ j).relativeInterior →
                    p ∈ (Ξ k).relativeInterior → False) ∧
              (∀ ⦃i j : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                i ≠ j →
                  p ∈ (Ξ i).relativeInterior →
                    p ∈ (Ξ j).relativeInterior →
                      ∃ m n : ℕ,
                        ∃ (hm : m + 1 < (Ξ i).vertices.length)
                          (hn : n + 1 < (Ξ j).vertices.length),
                          p ∈ segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∧
                            p ∈ segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1] ∧
                              ¬ ∃ t : ℝ,
                                (Ξ j).vertices[n + 1] - (Ξ j).vertices[n] =
                                  t • ((Ξ i).vertices[m + 1] - (Ξ i).vertices[m])) ∧
                (∀ ⦃i j : κ⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
                  i ≠ j →
                    p ∈ (Ξ i).relativeInterior →
                      p ∈ (Ξ j).relativeInterior →
                        q ∈ (Ξ i).relativeInterior →
                          q ∈ (Ξ j).relativeInterior →
                            p = q) := by
      sorry
    rcases chord_dependent_rectangular_splice with
      ⟨Ξ, hΞbasic, hΞnoShared, hΞnoTriple, hΞtransverse, hΞunique⟩
    exact ⟨Ξ, huv_boundary, hΞbasic, hΞnoShared, hΞnoTriple, hΞtransverse, hΞunique⟩
