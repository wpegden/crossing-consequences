import Mathlib.Tactic
import Tablet.PolygonalArcCollarControlRadiiExists

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarControlRadiiExistsBelow]
lemma PolygonalArcCollarControlRadiiExistsBelow (γ : PolygonalArc)
    (η r₀ r₁ : ℝ) :
    0 < η →
      0 < r₀ →
        0 < r₁ →
          let hsource : 0 < γ.vertices.length := by
            have hlen := γ.length_ge_two
            omega
          let htarget : γ.vertices.length - 1 < γ.vertices.length := by
            have hlen := γ.length_ge_two
            omega
          ∃ controlRadii : PolygonalArcCollarControlRadii γ η,
            controlRadii.radius ⟨0, hsource⟩ < r₀ ∧
              controlRadii.radius ⟨γ.vertices.length - 1, htarget⟩ < r₁ := by
-- BODY
  intro hη hr₀ hr₁
  sorry
