import Tablet.Preamble

-- [TABLET NODE: PolygonalArc]
structure PolygonalArc where
-- BODY
  vertices : List (EuclideanSpace ℝ (Fin 2))
  length_ge_two : 2 ≤ vertices.length
  source : EuclideanSpace ℝ (Fin 2)
  target : EuclideanSpace ℝ (Fin 2)
  source_eq_head : vertices.head? = some source
  target_eq_last : vertices.getLast? = some target
  simple_vertices : vertices.Nodup
  no_self_intersections :
    ∀ ⦃i j : ℕ⦄,
      (hi : i + 1 < vertices.length) →
      (hj : j + 1 < vertices.length) →
      i < j →
      Disjoint
        (openSegment ℝ vertices[i] vertices[i + 1])
        (openSegment ℝ vertices[j] vertices[j + 1])
