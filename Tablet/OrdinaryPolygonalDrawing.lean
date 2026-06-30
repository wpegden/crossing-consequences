import Tablet.PolygonalArc

-- [TABLET NODE: OrdinaryPolygonalDrawing]
structure OrdinaryPolygonalDrawing {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] where
-- BODY
  vertexPlacement : V → EuclideanSpace ℝ (Fin 2)
  vertexPlacement_injective : Function.Injective vertexPlacement
  edgeArc : G.edgeFinset → PolygonalArc
  crossingSet : Finset (EuclideanSpace ℝ (Fin 2))
  no_vertex_in_edge_interior : Prop
  no_three_edge_interiors_meet : Prop
  transverse_intersections : Prop
  no_shared_nondegenerate_subarc : Prop
  adjacentEdgeCrossingCount : ℕ
