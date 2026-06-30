import Tablet.ConnectedPlanarEdgeBound
import Tablet.OrdinaryPolygonalDrawing

open Classical
noncomputable section

-- [TABLET NODE: PlanarEdgeBound]
lemma PlanarEdgeBound {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] :
    (∃ D : OrdinaryPolygonalDrawing G, D.crossingSet.card = 0) →
      G.edgeFinset.card ≤ 3 * Fintype.card V := by
-- BODY
  sorry
