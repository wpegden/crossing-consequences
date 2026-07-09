import Tablet.ConnectedSubsetContainedInUniqueComplementComponent
import Tablet.DrawingFaceComponent
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartCollarChoiceData
import Tablet.PlaneDrawingDartSideStripData
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PlaneDrawingDartVertexSectorGeometry
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcOpenSegmentSubsetRelativeInterior
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcTerminalEndpointLeftCone
import Tablet.PolygonalSideStrips
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartSideStripDataFromCollarChoices]
lemma PlaneDrawingDartSideStripDataFromCollarChoices {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (A : PlaneDrawingDartArcData G D)
    (C : PlaneDrawingDartVertexSectorGeometry G D A)
    (P : PlaneDrawingDartCollarChoiceData G D A C) :
    ∃ S : PlaneDrawingDartSideStripData G D A C.star,
      (∀ d : G.Dart, S.leftSideStrip d = (P.sideStrips d).leftStrip) ∧
        (∀ d : G.Dart, S.rightSideStrip d = (P.sideStrips d).rightStrip) := by
-- BODY
  sorry
