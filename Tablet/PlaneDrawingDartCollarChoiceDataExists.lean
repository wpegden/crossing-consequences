import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.PlaneDrawingDartArcEndpointAwaySeparation
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartCollarChoiceData
import Tablet.PlaneDrawingDartCoherentSideStripsExist
import Tablet.PlaneDrawingDartVertexSectorGeometry
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PlaneDrawingSelectedEdgeAwayFromEndpointCompact
import Tablet.PolygonalArc
import Tablet.PolygonalArcCarrierCompact
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcCollarVertexLocalPieceData
import Tablet.PolygonalArcEndpointIsolation
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcOpenSegmentSubsetRelativeInterior
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcTerminalEndpointLeftCone
import Tablet.PolygonalSideStrips
import Tablet.PolygonalSideStripsReverseOfSameCarrier
import Tablet.PositiveSeparation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartCollarChoiceDataExists]
lemma PlaneDrawingDartCollarChoiceDataExists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D)
    (C : PlaneDrawingDartVertexSectorGeometry G D A) :
    Nonempty (PlaneDrawingDartCollarChoiceData G D A C) := by
-- BODY
  sorry
