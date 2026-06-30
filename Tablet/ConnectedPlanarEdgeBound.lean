import Tablet.SumFaceDegrees
import Tablet.FaceDegreeLowerBound
import Tablet.ConnectedEulerFormula
import Tablet.PlaneFaceData
import Tablet.PlaneFaceDataExists

open Classical
noncomputable section

-- [TABLET NODE: ConnectedPlanarEdgeBound]
lemma ConnectedPlanarEdgeBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    G.Connected → 3 ≤ Fintype.card V →
      (∃ D : OrdinaryPolygonalDrawing G, D.crossingSet.card = 0) →
        G.edgeFinset.card ≤ 3 * Fintype.card V - 6 := by
-- BODY
  sorry
