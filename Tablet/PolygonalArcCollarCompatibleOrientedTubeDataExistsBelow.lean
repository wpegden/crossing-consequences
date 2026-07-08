import Mathlib.Tactic
import Tablet.PlanarRot90ConeAvoidsRay
import Tablet.PlanarRot90SameSideConesDisjoint
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExists

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow]
lemma PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow (γ : PolygonalArc)
    {η : ℝ} (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments)
    (K₀ K₁ : ℝ) :
    0 < K₀ →
      0 < K₁ →
        let hfirst : 0 + 1 < γ.vertices.length := by
          have hlen := γ.length_ge_two
          omega
        let jlast : ℕ := γ.vertices.length - 2
        let hlast : jlast + 1 < γ.vertices.length := by
          have hlen := γ.length_ge_two
          dsimp [jlast]
          omega
        ∃ compatibleTubes :
          PolygonalArcCollarCompatibleOrientedTubeData γ controlRadii
            middleSegments forbiddenMargins,
          compatibleTubes.initialConeBound 0 hfirst < K₀ ∧
            compatibleTubes.terminalConeBound jlast hlast < K₁ := by
-- BODY
  intro hK₀ hK₁
  sorry
