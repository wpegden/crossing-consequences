import Tablet.PlaneDrawingDartCollarChoiceData
import Tablet.PlaneDrawingDartSectorWitnessData
import Tablet.PlaneDrawingDartSideStripData
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PlaneDrawingDartVertexSectorGeometry
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarVertexLocalPieceData
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcTerminalEndpointLeftCone
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartSectorWitnessDataFromCollarChoices]
lemma PlaneDrawingDartSectorWitnessDataFromCollarChoices {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (A : PlaneDrawingDartArcData G D)
    (C : PlaneDrawingDartVertexSectorGeometry G D A)
    (P : PlaneDrawingDartCollarChoiceData G D A C)
    (S : PlaneDrawingDartSideStripData G D A C.star)
    (hleft : ∀ d : G.Dart, S.leftSideStrip d = (P.sideStrips d).leftStrip) :
    Nonempty (PlaneDrawingDartSectorWitnessData G D A C.star S) := by
-- BODY
  sorry
