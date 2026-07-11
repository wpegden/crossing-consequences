import Tablet.PlaneFaceData
import Tablet.PlaneFaceDataOneFaceOfPolygonallyPathConnectedComplement
import Tablet.PendantArcComplementConnected
import Tablet.OrdinaryDrawingImageCompact
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonallyPathConnected
import Tablet.DrawingFaceComponent
import Tablet.ComplementComponent
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Classical
noncomputable section

-- [TABLET NODE: PlaneTreeOneFace]
lemma PlaneTreeOneFace {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) :
    G.IsTree → @Fintype.card A.Face A.faceFintype = 1 := by
-- BODY
  intro _hTree
  exact PlaneFaceDataOneFaceOfPolygonallyPathConnectedComplement G D A
    (by
      sorry)
    (by
      sorry)
