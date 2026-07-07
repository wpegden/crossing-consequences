import Tablet.PolygonalArcCollarCompatibleOrientedTubeData
import Tablet.PlanarRot90ConeAvoidsRay
import Tablet.PlanarRot90SameSideConesDisjoint
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarCompatibleOrientedTubeDataExists]
lemma PolygonalArcCollarCompatibleOrientedTubeDataExists (γ : PolygonalArc) {η : ℝ}
    (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments) :
    Nonempty
      (PolygonalArcCollarCompatibleOrientedTubeData γ controlRadii middleSegments
        forbiddenMargins) := by
-- BODY
  sorry
