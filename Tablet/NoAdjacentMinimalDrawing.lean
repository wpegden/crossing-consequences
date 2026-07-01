import Tablet.BigonReroute
import Tablet.CrossingNumber
import Tablet.CrossingNumberAttained
import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.FinitePolygonalPerturbation
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArcCollar
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: NoAdjacentMinimalDrawing]
lemma NoAdjacentMinimalDrawing {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G,
      D.crossingSet.card = CrossingNumber G ∧ D.adjacentEdgeCrossingCount = 0 := by
-- BODY
  sorry
