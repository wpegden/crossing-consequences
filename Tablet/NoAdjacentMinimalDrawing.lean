import Tablet.AdjacentEdgeTailFreeReroute
import Tablet.CrossingNumber
import Tablet.CrossingNumberAttained

open Classical
noncomputable section

-- [TABLET NODE: NoAdjacentMinimalDrawing]
lemma NoAdjacentMinimalDrawing {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G,
      D.crossingSet.card = CrossingNumber G ∧ D.adjacentEdgeCrossingCount = 0 := by
-- BODY
  obtain ⟨D, hDmin, hminimal⟩ := CrossingNumberAttained G
  refine ⟨D, hDmin, ?_⟩
  by_contra hadj
  rw [D.adjacentEdgeCrossingCount_eq] at hadj
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hadj
  rw [Finset.mem_filter] at hx
  rcases hx with ⟨hxCross, alpha, beta, hab, ⟨u, hua, hub⟩, hxa, hxb⟩
  obtain ⟨D', hdecrease⟩ :=
    AdjacentEdgeTailFreeReroute G D alpha beta u hab hua hub
      ⟨x, hxCross, hxa, hxb⟩
  have hlower := hminimal D'
  omega
