import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarSeparatedTubeDataExists
import Tablet.PolygonalArcCollarVertexLocalPieceDataExists

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarLocalSideDataExists]
lemma PolygonalArcCollarLocalSideDataExists (γ : PolygonalArc) {η : ℝ}
    (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments) :
    ∃ orientedTubes :
        PolygonalArcCollarOrientedSeparatedTubeData γ controlRadii middleSegments
          forbiddenMargins,
      ∃ vertexLocalPieces :
          PolygonalArcCollarVertexLocalPieceData γ controlRadii middleSegments
            forbiddenMargins orientedTubes.toPolygonalArcCollarSeparatedTubeData,
        Nonempty
          (PolygonalArcCollarLocalSideData γ controlRadii middleSegments
            forbiddenMargins orientedTubes vertexLocalPieces) := by
-- BODY
  sorry
