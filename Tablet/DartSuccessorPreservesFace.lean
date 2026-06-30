import Tablet.PlaneFaceData
import Tablet.PolygonalArcCollar

open Classical
noncomputable section

-- [TABLET NODE: DartSuccessorPreservesFace]
lemma DartSuccessorPreservesFace {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) :
    ∀ d : G.Dart, A.leftFace (A.successor d) = A.leftFace d := by
-- BODY
  sorry
