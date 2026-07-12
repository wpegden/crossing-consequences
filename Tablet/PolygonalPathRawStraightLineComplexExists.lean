import Tablet.PolygonalPathPairwiseCutVertexSetExists
import Tablet.PolygonalPathRawStraightLineComplex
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
  sorry
