import Tablet.ComplementComponent
import Tablet.DrawingFaceComponent
import Tablet.FinitePolygonalSetComplementComponents
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageFinitePolygonalSet
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PlaneDrawingDartSectorCompatibility
import Tablet.PlaneDrawingDartSectorData
import Tablet.PlaneFaceData

open Classical
noncomputable section

-- [TABLET NODE: PlaneFaceDataExists]
lemma PlaneFaceDataExists {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) :
    Nonempty (PlaneFaceData G D) := by
-- BODY
  sorry
