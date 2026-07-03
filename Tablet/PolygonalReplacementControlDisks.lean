import Tablet.PolygonalReplacementControlDiskData
import Tablet.PolygonalReplacementControlCenterDisks

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementControlDisks]
lemma PolygonalReplacementControlDisks {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    Nonempty (PolygonalReplacementControlDiskData G D) := by
-- BODY
  obtain ⟨vertexRadius, intersectionRadius, hvertex_pos, hintersection_pos,
      hvertex_vertex, hvertex_intersection, hintersection_intersection⟩ :=
    PolygonalReplacementControlCenterDisks G D
  refine ⟨{
    vertexRadius := vertexRadius
    vertexRadius_pos := hvertex_pos
    intersectionRadius := intersectionRadius
    intersectionRadius_pos := hintersection_pos
    vertex_vertex_disjoint := ?_
    vertex_intersection_disjoint := ?_
    intersection_intersection_disjoint := ?_
    vertex_disk_meets_only_incident_edges := ?_
    vertex_boundary_unique := ?_
    vertex_boundary_point_edge_unique := ?_
    intersection_disk_meets_only_passing_edges := ?_
    intersection_boundary_two_points := ?_
    intersection_boundary_point_edge_unique := ?_ }⟩
  · exact hvertex_vertex
  · exact hvertex_intersection
  · exact hintersection_intersection
  · sorry
  · sorry
  · sorry
  · sorry
  · sorry
  · sorry
