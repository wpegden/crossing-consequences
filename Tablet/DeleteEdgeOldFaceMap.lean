import Tablet.PlaneFaceData
import Tablet.DrawingFaceComponent
import Tablet.ComplementComponent
import Tablet.OrdinaryDrawingImage
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Classical
noncomputable section

-- [TABLET NODE: DeleteEdgeOldFaceMap]
lemma DeleteEdgeOldFaceMap {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (A : PlaneFaceData G D) (e : G.edgeFinset) :
    let Gdel : SimpleGraph V := G.deleteEdges {e.1}
    ∀ (Ddel : OrdinaryPolygonalDrawing Gdel) (Adel : PlaneFaceData Gdel Ddel),
      Ddel.vertexPlacement = D.vertexPlacement →
        (∀ ed : Gdel.edgeFinset,
          ∃ eG : G.edgeFinset, eG.1 = ed.1 ∧ eG.1 ≠ e.1 ∧
            Ddel.edgeArc ed = D.edgeArc eG) →
          ∃ oldToNew : A.Face → Adel.Face,
            ∀ F : A.Face, A.faceSet F ⊆ Adel.faceSet (oldToNew F) := by
-- BODY
  sorry
