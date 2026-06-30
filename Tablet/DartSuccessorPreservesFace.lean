import Tablet.PlaneFaceData
import Tablet.PolygonalArcCollar

open Classical
noncomputable section

-- [TABLET NODE: DartSuccessorPreservesFace]
lemma DartSuccessorPreservesFace {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) :
    (∀ d : G.Dart, A.leftFace (A.successor d) = A.leftFace d) ∧
      ∀ F : A.Face, ∀ d : G.Dart, A.leftFace d = F →
        (∀ n : ℕ, A.leftFace ((A.successor^[n]) d) = F) ∧
          ∀ n : ℕ, A.leftFace (((A.successor.symm)^[n]) d) = F := by
-- BODY
  sorry
