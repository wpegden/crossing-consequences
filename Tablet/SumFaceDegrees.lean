import Tablet.PlaneFaceData

open Classical
noncomputable section

-- [TABLET NODE: SumFaceDegrees]
lemma SumFaceDegrees {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) :
    ((@Finset.univ A.Face A.faceFintype).sum A.faceDegree) =
      2 * G.edgeFinset.card := by
-- BODY
  sorry
