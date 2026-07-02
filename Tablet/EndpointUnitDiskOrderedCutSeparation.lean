import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: EndpointUnitDiskOrderedCutSeparation]
lemma EndpointUnitDiskOrderedCutSeparation
    {A B z1 z2 u1 v1 u2 v2 : EuclideanSpace ℝ (Fin 2)}
    {rho1 rho2 t1 t2 e1 x1 e2 x2 : ℝ}
    (hdisj : Disjoint (Metric.closedBall z1 rho1) (Metric.closedBall z2 rho2))
    (hcut1 : Metric.closedBall z1 rho1 ∩ segment ℝ A B = segment ℝ u1 v1)
    (hcut2 : Metric.closedBall z2 rho2 ∩ segment ℝ A B = segment ℝ u2 v2)
    (hu1 : u1 = AffineMap.lineMap A B e1)
    (hv1 : v1 = AffineMap.lineMap A B x1)
    (hu2 : u2 = AffineMap.lineMap A B e2)
    (hv2 : v2 = AffineMap.lineMap A B x2)
    (he1t1 : e1 < t1) (ht1x1 : t1 < x1)
    (ht12 : t1 < t2) (he2t2 : e2 < t2) (ht2x2 : t2 < x2) :
    x1 < e2 := by
-- BODY
  have lineMap_mem_segment_of_between :
      ∀ {alpha beta s : ℝ}, alpha < beta → alpha ≤ s → s ≤ beta →
        AffineMap.lineMap A B s ∈
          segment ℝ (AffineMap.lineMap A B alpha) (AffineMap.lineMap A B beta) := by
    intro alpha beta s halpha_beta halpha_s hs_beta
    rw [segment_eq_image_lineMap]
    let theta : ℝ := (s - alpha) / (beta - alpha)
    refine ⟨theta, ?_, ?_⟩
    · constructor
      · dsimp [theta]
        exact div_nonneg (sub_nonneg.mpr halpha_s)
          (sub_nonneg.mpr halpha_beta.le)
      · dsimp [theta]
        rw [div_le_one (sub_pos.mpr halpha_beta)]
        linarith
    · ext k
      simp [theta, AffineMap.lineMap_apply_module]
      field_simp [sub_ne_zero.mpr halpha_beta.ne']
      ring
  by_contra hxnot
  have he2_le_x1 : e2 ≤ x1 := le_of_not_gt hxnot
  let s : ℝ := max e1 e2
  have he1_lt_x1 : e1 < x1 := he1t1.trans ht1x1
  have he2_lt_x2 : e2 < x2 := he2t2.trans ht2x2
  have hs_e1 : e1 ≤ s := le_max_left e1 e2
  have hs_e2 : e2 ≤ s := le_max_right e1 e2
  have he1_le_x2 : e1 ≤ x2 := by linarith
  have hs_x1 : s ≤ x1 := max_le (le_of_lt he1_lt_x1) he2_le_x1
  have hs_x2 : s ≤ x2 := max_le he1_le_x2 (le_of_lt he2_lt_x2)
  have hp1seg : AffineMap.lineMap A B s ∈ segment ℝ u1 v1 := by
    simpa [hu1, hv1] using
      lineMap_mem_segment_of_between he1_lt_x1 hs_e1 hs_x1
  have hp2seg : AffineMap.lineMap A B s ∈ segment ℝ u2 v2 := by
    simpa [hu2, hv2] using
      lineMap_mem_segment_of_between he2_lt_x2 hs_e2 hs_x2
  have hp1inter :
      AffineMap.lineMap A B s ∈ Metric.closedBall z1 rho1 ∩ segment ℝ A B := by
    simpa [hcut1] using hp1seg
  have hp2inter :
      AffineMap.lineMap A B s ∈ Metric.closedBall z2 rho2 ∩ segment ℝ A B := by
    simpa [hcut2] using hp2seg
  exact (Set.disjoint_left.mp hdisj) hp1inter.1 hp2inter.1
