import Tablet.DeletedEdgeComplementComponents
import Tablet.PlaneFaceData
import Tablet.DrawingFaceComponent
import Tablet.ComplementComponent
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalSideStrips
import Tablet.PlaneDrawingDartSectorCompatibility
import Tablet.PlaneDrawingDartSectorData
import Tablet.OrdinaryDrawingImageComplementOpen
import Tablet.OpenConnectedComponentPolygonallyConnected
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Classical
noncomputable section

-- [TABLET NODE: DeleteEdgeInheritedFaceData]
lemma DeleteEdgeInheritedFaceData {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) (e : G.edgeFinset) :
    let Gdel : SimpleGraph V := G.deleteEdges {e.1}
    ∃ Ddel : OrdinaryPolygonalDrawing Gdel,
      ∃ Adel : PlaneFaceData Gdel Ddel,
        Ddel.crossingSet.card = 0 ∧
          Ddel.vertexPlacement = D.vertexPlacement ∧
            ∀ ed : Gdel.edgeFinset,
              ∃ eG : G.edgeFinset, eG.1 = ed.1 ∧ eG.1 ≠ e.1 ∧
                Ddel.edgeArc ed = D.edgeArc eG := by
-- BODY
  sorry
