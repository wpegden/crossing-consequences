import Tablet.CrossingNumber
import Tablet.OrdinaryPolygonalDrawing

open Classical
noncomputable section

-- [TABLET NODE: CrossingNumberAttained]
lemma CrossingNumberAttained {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G,
      D.crossingSet.card = CrossingNumber G ∧
        ∀ D' : OrdinaryPolygonalDrawing G,
          CrossingNumber G ≤ D'.crossingSet.card := by
-- BODY
  sorry
