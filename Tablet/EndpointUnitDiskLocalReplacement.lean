import Tablet.EndpointRectangularWireReplacement

open Classical
noncomputable section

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
        ∀ (m : κ → ℝ), Function.Injective m →
          ∃ ε H : ℝ,
            ∃ L R : κ → EuclideanSpace ℝ (Fin 2),
              0 < ε ∧
                0 < H ∧
                  (∀ i, (L i) 0 = -ε) ∧
                    (∀ i, (R i) 0 = ε) ∧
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
      intro m hm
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
      let ε : ℝ := r / (2 * (C + 1))
      let H : ℝ := C * ε
      have hden_pos : 0 < 2 * (C + 1) := by positivity
      have hεpos : 0 < ε := by
        dsimp [ε]
        exact div_pos hr hden_pos
      have hHpos : 0 < H := by
        dsimp [H]
        positivity
      let L : κ → EuclideanSpace ℝ (Fin 2) := fun i => point (-ε) (-(m i * ε))
      let R : κ → EuclideanSpace ℝ (Fin 2) := fun i => point ε (m i * ε)
      refine ⟨ε, H, L, R, hεpos, hHpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
        have hCeps : (C + 1) * ε = r / 2 := by
          dsimp [ε]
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
          rw [hCeps]
          nlinarith [hr_sq_pos]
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
                                u i = toWorld (point (-α) (-(m i * α))) ∧
                                  v i = toWorld (point β (m i * β))) := by
      sorry
    obtain ⟨toWorld, m, hm_inj, hframe_zero, hframe_ball, hframe_closedBall,
      hframe_segment, hframe_openSegment, hframe_chords⟩ := chord_slope_frame
    obtain ⟨ε, H, L, R, hε, hH, hLx, hRx, hLy, hRy, hLinj, hRinj, horder,
      hrect_ball0⟩ := slope_rectangular_side_data m hm_inj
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
