import Tablet.PolygonalArcInteriorTwoRaySectorModel
import Tablet.PolygonalArcEndpointTaperedWedgeModel
import Tablet.PolygonalArcEndpointDiskCappedTaperModel
import Tablet.PolygonalArcEndpointDiskCappedTaperChartTransport
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcInteriorTwoRaySectorOrientationChoice
import Tablet.PolygonalArcInteriorTwoRaySectorChartTransport
import Tablet.PolygonalArcInteriorIncomingFramePositiveHalfTubeSectorRouting
import Tablet.PolygonalArcInteriorIncomingFrameSignedHalfTubeSectorRouting
import Tablet.PolygonalArcInteriorOutgoingFrameSignedHalfTubeSectorRouting
import Tablet.PolygonalArcOpenSegmentSubsetRelativeInterior
import Tablet.PolygonalArcInteriorVertexMemRelativeInterior
import Tablet.PolygonalArcCollarLocalTopologyData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarLocalTopologyDataExists]
lemma PolygonalArcCollarLocalTopologyDataExists (γ : PolygonalArc) {η : ℝ}
    (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments)
    (compatibleTubes :
      PolygonalArcCollarCompatibleOrientedTubeData γ controlRadii middleSegments
        forbiddenMargins)
    (vertexLocalPieces :
      PolygonalArcCollarVertexLocalPieceData γ controlRadii middleSegments
        forbiddenMargins
        compatibleTubes.orientedTubes.toPolygonalArcCollarSeparatedTubeData) :
    Nonempty
      (PolygonalArcCollarLocalTopologyData γ controlRadii middleSegments
        forbiddenMargins compatibleTubes vertexLocalPieces) := by
-- BODY
  sorry
