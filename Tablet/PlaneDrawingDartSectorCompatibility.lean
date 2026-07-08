import Tablet.ComplementComponent
import Tablet.DrawingFaceComponent
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PlaneDrawingDartSectorData
import Tablet.PolygonalArc
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartSectorCompatibility]
lemma PlaneDrawingDartSectorCompatibility {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0) :
    Nonempty (PlaneDrawingDartSectorData G D) := by
-- BODY
  sorry
