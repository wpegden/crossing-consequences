import Tablet.PolygonalPathPairwiseCutVertexSetExists
import Tablet.PolygonalPathRawStraightLineComplex
import Tablet.PolygonalPathRetainedElementaryEdgeNoCutOpen
import Tablet.PolygonalPathRetainedElementaryEdgesExists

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
  sorry
