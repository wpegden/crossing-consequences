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
    exact ⟨u, v, hu_sphere, hv_sphere, hu_open, hv_open, hinter, hopen_uv_ball⟩
  have hdiameter :
      ∀ i : κ,
        ∃ u v : EuclideanSpace ℝ (Fin 2),
          u ∈ Metric.sphere z r ∧
            v ∈ Metric.sphere z r ∧
              u ∈ openSegment ℝ (a i.1) z ∧
                v ∈ openSegment ℝ z (b i.1) ∧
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
  have huv_inter :
      ∀ i : κ,
        Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) =
          segment ℝ (u i) (v i) :=
    fun i => (huv i).2.2.2.2.1
  have huv_open_ball : ∀ i : κ, openSegment ℝ (u i) (v i) ⊆ Metric.ball z r :=
    fun i => (huv i).2.2.2.2.2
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
  -- The remaining work is the rectangular replacement and the oriented
  -- polygonal-arc splice between the already constructed boundary points.  The
  -- next block isolates the standard slope-to-rectangle package used after
  -- translating/rotating coordinates so that the incident chord slopes are
  -- finite and distinct.
  have rectangular_side_data :
      ∀ (m : κ → ℝ), Function.Injective m →
        ∃ ε H : ℝ, ∃ L R : κ → EuclideanSpace ℝ (Fin 2),
          0 < ε ∧ 0 < H ∧
            (∀ i, (L i) 0 = -ε) ∧
              (∀ i, (R i) 0 = ε) ∧
                (∀ i, |(L i) 1| < H) ∧
                  (∀ i, |(R i) 1| < H) ∧
                    Function.Injective L ∧
                      Function.Injective R ∧
                        (∀ i j, (L i) 1 < (L j) 1 ↔ (R j) 1 < (R i) 1) ∧
                          ({p : EuclideanSpace ℝ (Fin 2) |
                            -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} ⊆
                              Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) := by
    intro m hm
    let pointOf : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x y => WithLp.toLp 2 (fun k : Fin 2 => if k = 0 then x else y)
    let C : ℝ := (∑ i : κ, |m i|) + 1
    have hCpos : 0 < C := by
      have hsum_nonneg : 0 ≤ ∑ i : κ, |m i| :=
        Finset.sum_nonneg fun i _ => abs_nonneg (m i)
      dsimp [C]
      linarith
    have hC_bound : ∀ i : κ, |m i| < C := by
      intro i
      have hle : |m i| ≤ ∑ j : κ, |m j| := by
        classical
        exact Finset.single_le_sum (fun j _ => abs_nonneg (m j)) (Finset.mem_univ i)
      dsimp [C]
      linarith
    let H : ℝ := r / 4
    let ε : ℝ := H / (C + 1)
    have hH : 0 < H := by
      dsimp [H]
      linarith
    have hC1pos : 0 < C + 1 := by linarith
    have hε : 0 < ε := by
      dsimp [ε]
      exact div_pos hH hC1pos
    have hε_le_H : ε ≤ H := by
      dsimp [ε]
      rw [div_le_iff₀ hC1pos]
      nlinarith [hH, hCpos]
    have htwoHsq_lt_rsq : 2 * H ^ 2 < r ^ 2 := by
      dsimp [H]
      nlinarith [hr]
    let L : κ → EuclideanSpace ℝ (Fin 2) :=
      fun i => pointOf (-ε) (-(m i * ε))
    let R : κ → EuclideanSpace ℝ (Fin 2) :=
      fun i => pointOf ε (m i * ε)
    refine ⟨ε, H, L, R, hε, hH, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      simp [L, pointOf]
    · intro i
      simp [R, pointOf]
    · intro i
      have hmul : |m i| * ε < H := by
        have hlt : |m i| < C + 1 := by linarith [hC_bound i]
        calc
          |m i| * ε < (C + 1) * ε := mul_lt_mul_of_pos_right hlt hε
          _ = H := by
            dsimp [ε]
            field_simp [hC1pos.ne']
      simpa [L, pointOf, abs_mul, abs_of_pos hε] using hmul
    · intro i
      have hmul : |m i| * ε < H := by
        have hlt : |m i| < C + 1 := by linarith [hC_bound i]
        calc
          |m i| * ε < (C + 1) * ε := mul_lt_mul_of_pos_right hlt hε
          _ = H := by
            dsimp [ε]
            field_simp [hC1pos.ne']
      simpa [R, pointOf, abs_mul, abs_of_pos hε] using hmul
    · intro i j hij
      apply hm
      have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hij
      have hy' : -(m i * ε) = -(m j * ε) := by
        simpa [L, pointOf] using hy
      have hmul : m i * ε = m j * ε := by linarith
      exact mul_right_cancel₀ hε.ne' hmul
    · intro i j hij
      apply hm
      have hy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hij
      have hy' : m i * ε = m j * ε := by
        simpa [R, pointOf] using hy
      exact mul_right_cancel₀ hε.ne' hy'
    · intro i j
      constructor
      · intro h
        have h' : -(m i * ε) < -(m j * ε) := by
          simpa [L, pointOf] using h
        have hmul : m j * ε < m i * ε := by linarith
        simpa [R, pointOf] using hmul
      · intro h
        have h' : m j * ε < m i * ε := by
          simpa [R, pointOf] using h
        have hmul : -(m i * ε) < -(m j * ε) := by linarith
        simpa [L, pointOf] using hmul
    · intro p hp
      have hp0_abs_le_ε : |p 0| ≤ ε := abs_le.mpr ⟨hp.1, hp.2.1⟩
      have hp0_abs : |p 0| ≤ H := hp0_abs_le_ε.trans hε_le_H
      have hp1_abs : |p 1| ≤ H := abs_le.mpr ⟨hp.2.2.1, hp.2.2.2⟩
      have hp0_sq : (p 0) ^ 2 ≤ H ^ 2 := by
        rw [sq_le_sq]
        simpa [abs_of_nonneg hH.le] using hp0_abs
      have hp1_sq : (p 1) ^ 2 ≤ H ^ 2 := by
        rw [sq_le_sq]
        simpa [abs_of_nonneg hH.le] using hp1_abs
      have hnorm_sq_le : ‖p‖ ^ 2 ≤ 2 * H ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        nlinarith
      have hnorm_sq_lt : ‖p‖ ^ 2 < r ^ 2 :=
        lt_of_le_of_lt hnorm_sq_le htwoHsq_lt_rsq
      have hnorm_lt : ‖p‖ < r :=
        (sq_lt_sq₀ (norm_nonneg p) hr.le).mp hnorm_sq_lt
      simpa [Metric.mem_ball, dist_eq_norm] using hnorm_lt
  have finite_real_injection : ∃ m : κ → ℝ, Function.Injective m := by
    let e := Fintype.equivFin κ
    let m : κ → ℝ := fun i => (e i : ℕ)
    refine ⟨m, ?_⟩
    intro i j hij
    apply e.injective
    apply Fin.ext
    have hn : ((e i : ℕ) : ℝ) = ((e j : ℕ) : ℝ) := by
      simpa [m] using hij
    exact_mod_cast hn
  obtain ⟨m, hm⟩ := finite_real_injection
  obtain ⟨ε, H, L, R, hε, hH, hLx, hRx, hLy, hRy, hLinj, hRinj,
      horder, hrect_ball0⟩ := rectangular_side_data m hm
  obtain ⟨M, Γ, hMinj, hMcoord, hMorder, hΓbasic, hΓnoShared, hΓnoTriple,
      hΓtransverse, hΓunique⟩ :=
    EndpointRectangularWireReplacement ε H L R hε hH hLx hRx hLy hRy hLinj hRinj
      horder
  have hΓ_carrier_ball0 :
      ∀ i : κ, (Γ i).carrier ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro i p hp
    exact hrect_ball0 ((hΓbasic i).2.2.2.1 hp)
  have hΓ_relative_ball0 :
      ∀ i : κ, (Γ i).relativeInterior ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro i p hp
    have hrect_closed :
        p ∈ {p : EuclideanSpace ℝ (Fin 2) |
          -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} := by
      have hopen := (hΓbasic i).2.2.2.2 hp
      exact ⟨le_of_lt hopen.1, le_of_lt hopen.2.1, le_of_lt hopen.2.2.1,
        le_of_lt hopen.2.2.2⟩
    exact hrect_ball0 hrect_closed
  let τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun p => z + p
  have hτ_closed_of_ball0 :
      ∀ {p : EuclideanSpace ℝ (Fin 2)},
        p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r →
          τ p ∈ Metric.closedBall z r := by
    intro p hp
    rw [Metric.mem_ball] at hp
    rw [Metric.mem_closedBall]
    have hdist : dist (z + p) z = ‖p‖ := by
      rw [dist_eq_norm]
      congr 1
      abel
    rw [hdist]
    simpa [dist_eq_norm] using le_of_lt hp
  have hL_ball0 : ∀ i : κ, L i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro i
    apply hrect_ball0
    have hy := abs_lt.mp (hLy i)
    constructor
    · rw [hLx i]
    · constructor
      · rw [hLx i]
        linarith [hε]
      · exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hM_ball0 : ∀ i : κ, M i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro i
    apply hrect_ball0
    have hy := abs_lt.mp (hMcoord i).2
    constructor
    · rw [(hMcoord i).1]
      linarith [hε]
    · constructor
      · rw [(hMcoord i).1]
        linarith [hε]
      · exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hR_ball0 : ∀ i : κ, R i ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
    intro i
    apply hrect_ball0
    have hy := abs_lt.mp (hRy i)
    constructor
    · rw [hRx i]
      linarith [hε]
    · constructor
      · rw [hRx i]
      · exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  have hτL_closed : ∀ i : κ, τ (L i) ∈ Metric.closedBall z r := fun i =>
    hτ_closed_of_ball0 (hL_ball0 i)
  have hτM_closed : ∀ i : κ, τ (M i) ∈ Metric.closedBall z r := fun i =>
    hτ_closed_of_ball0 (hM_ball0 i)
  have hτR_closed : ∀ i : κ, τ (R i) ∈ Metric.closedBall z r := fun i =>
    hτ_closed_of_ball0 (hR_ball0 i)
  let Ξ : κ → PolygonalArc := fun i =>
    { vertices := [u i, τ (L i), τ (M i), τ (R i), v i]
      length_ge_two := by norm_num
      source := u i
      target := v i
      source_eq_head := by simp
      target_eq_last := by simp
      carrier :=
        {p | ∃ n : ℕ,
          ∃ hn : n + 1 < [u i, τ (L i), τ (M i), τ (R i), v i].length,
            p ∈ segment ℝ
              [u i, τ (L i), τ (M i), τ (R i), v i][n]
              [u i, τ (L i), τ (M i), τ (R i), v i][n + 1]}
      relativeInterior :=
        {p | ∃ n : ℕ,
          ∃ hn : n + 1 < [u i, τ (L i), τ (M i), τ (R i), v i].length,
            p ∈ segment ℝ
              [u i, τ (L i), τ (M i), τ (R i), v i][n]
              [u i, τ (L i), τ (M i), τ (R i), v i][n + 1]} \
          ({u i, v i} : Set (EuclideanSpace ℝ (Fin 2)))
      carrier_eq := by rfl
      relativeInterior_eq := by rfl
      simple_vertices := by
        sorry
      segment_intersections := by
        sorry
      vertices_avoid_nonincident_interiors := by
        sorry }
  have hΞ_carrier_closed : ∀ i : κ, (Ξ i).carrier ⊆ Metric.closedBall z r := by
    intro i p hp
    rw [(Ξ i).carrier_eq] at hp
    rcases hp with ⟨n, hn, hpseg⟩
    have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by
      have hn' : n + 1 < 5 := by
        simpa [Ξ] using hn
      omega
    rcases hn_cases with rfl | rfl | rfl | rfl
    · have hpseg' : p ∈ segment ℝ (u i) (τ (L i)) := by
        simpa [Ξ] using hpseg
      exact (convex_closedBall z r).segment_subset (hu_closed i) (hτL_closed i) hpseg'
    · have hpseg' : p ∈ segment ℝ (τ (L i)) (τ (M i)) := by
        simpa [Ξ] using hpseg
      exact (convex_closedBall z r).segment_subset (hτL_closed i) (hτM_closed i) hpseg'
    · have hpseg' : p ∈ segment ℝ (τ (M i)) (τ (R i)) := by
        simpa [Ξ] using hpseg
      exact (convex_closedBall z r).segment_subset (hτM_closed i) (hτR_closed i) hpseg'
    · have hpseg' : p ∈ segment ℝ (τ (R i)) (v i) := by
        simpa [Ξ] using hpseg
      exact (convex_closedBall z r).segment_subset (hτR_closed i) (hv_closed i) hpseg'
  refine ⟨Ξ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact huv_boundary
  · intro i
    refine ⟨rfl, rfl, hΞ_carrier_closed i, ?_⟩
    intro p hp
    sorry
  · sorry
  · sorry
  · sorry
  · sorry
