import Tablet.AdjacentEdgeTailFreeReroute
import Tablet.OrdinaryPolygonalDrawing

open Classical
noncomputable section

-- [TABLET NODE: AdjacentCrossingTailFreeReduction]
lemma AdjacentCrossingTailFreeReduction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) :
    D.adjacentEdgeCrossingCount ≠ 0 →
      ∃ D' : OrdinaryPolygonalDrawing G,
        D'.crossingSet.card < D.crossingSet.card := by
-- BODY
  intro hcount
  rw [D.adjacentEdgeCrossingCount_eq] at hcount
  obtain ⟨x, hx⟩ := Finset.card_ne_zero.mp hcount
  rw [Finset.mem_filter] at hx
  rcases hx with ⟨hxCross, alpha, beta, hab, ⟨u, hua, hub⟩, hxa, hxb⟩
  exact AdjacentEdgeTailFreeReroute G D alpha beta u hab hua hub
    ⟨x, hxCross, hxa, hxb⟩
