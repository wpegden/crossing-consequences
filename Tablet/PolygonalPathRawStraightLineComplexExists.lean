import Tablet.PolygonalPathPairwiseCutVertexSetExists
import Tablet.PolygonalPathRawStraightLineComplex
import Tablet.PolygonalPathRetainedElementaryEdgeNoCutOpen
import Tablet.PolygonalPathRetainedElementaryEdgesExists
import Tablet.PolygonalPathRetainedElementaryEdgesDistinctMeetAtCommonEndpoints

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathRawStraightLineComplexExists]
lemma PolygonalPathRawStraightLineComplexExists (γ : PolygonalPath) :
    Nonempty (PolygonalPathRawStraightLineComplex γ) := by
-- BODY
  rcases PolygonalPathPairwiseCutVertexSetExists γ with
    ⟨cutVertices, hcut_original, hcut_finite_pair, hcut_infinite_pair⟩
  rcases PolygonalPathRetainedElementaryEdgesExists γ cutVertices hcut_original with
    ⟨retainedEdgesData⟩
  have retained_no_cut_open :
      ∀ e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        e ∈ retainedEdgesData.retainedEdges →
          ∀ v : EuclideanSpace ℝ (Fin 2),
            v ∈ cutVertices → v ∉ openSegment ℝ e.1 e.2 :=
    PolygonalPathRetainedElementaryEdgeNoCutOpen γ cutVertices retainedEdgesData
  have retained_distinct_edges_meet_at_common_endpoints :
      ∀ e f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        e ∈ retainedEdgesData.retainedEdges →
          f ∈ retainedEdgesData.retainedEdges →
            e ≠ f →
              segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 =
                ({e.1, e.2} : Set (EuclideanSpace ℝ (Fin 2))) ∩
                  ({f.1, f.2} : Set (EuclideanSpace ℝ (Fin 2))) :=
    PolygonalPathRetainedElementaryEdgesDistinctMeetAtCommonEndpoints
      γ cutVertices hcut_finite_pair retainedEdgesData
  sorry
