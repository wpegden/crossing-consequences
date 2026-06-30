import Tablet.DartSuccessorPreservesFace
import Tablet.EveryFaceIncidentDart
import Tablet.PlaneFaceData
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Classical
noncomputable section

-- [TABLET NODE: FaceDegreeLowerBound]
lemma FaceDegreeLowerBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) :
    G.Connected → 3 ≤ Fintype.card V → 0 < G.edgeFinset.card →
      ∀ F : A.Face, 3 ≤ A.faceDegree F := by
-- BODY
  sorry
