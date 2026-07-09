import Tablet.PlaneDrawingDartArcData
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartArcDataExists]
lemma PlaneDrawingDartArcDataExists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0) :
    Nonempty (PlaneDrawingDartArcData G D) := by
-- BODY
  sorry
