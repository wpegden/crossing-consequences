import Tablet.BigonReroute
import Tablet.CrossingNumber
import Tablet.CrossingNumberAttained
import Tablet.InnermostLensReroute
import Tablet.OrdinaryPolygonalDrawing

open Classical
noncomputable section

-- [TABLET NODE: NoAdjacentMinimalDrawing]
lemma NoAdjacentMinimalDrawing {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G,
      D.crossingSet.card = CrossingNumber G ∧ D.adjacentEdgeCrossingCount = 0 := by
-- BODY
  sorry
