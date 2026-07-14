import Tablet.AdjacentCrossingTailFreeReduction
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
  obtain ⟨D', hdecrease⟩ := AdjacentCrossingTailFreeReduction G D hadj
  have hlower := hminimal D'
  omega
