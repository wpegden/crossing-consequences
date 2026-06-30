import Tablet.PlaneTreeOneFace
import Tablet.DeleteNonbridgeMergesFaces
import Tablet.PlaneFaceData

open Classical
noncomputable section

-- [TABLET NODE: ConnectedEulerFormula]
lemma ConnectedEulerFormula {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) :
    G.Connected →
      (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) +
        (@Fintype.card A.Face A.faceFintype : ℤ) = 2 := by
-- BODY
  sorry
