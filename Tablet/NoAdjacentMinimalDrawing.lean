import Tablet.BigonReroute
import Tablet.BigonRerouteOrderedBetaTailData
import Tablet.CrossingNumber
import Tablet.CrossingNumberAttained
import Tablet.OrdinaryPolygonalDrawing
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: NoAdjacentMinimalDrawing]
lemma NoAdjacentMinimalDrawing {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G,
      D.crossingSet.card = CrossingNumber G ∧ D.adjacentEdgeCrossingCount = 0 := by
-- BODY
  sorry
