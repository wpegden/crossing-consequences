import Tablet.PolygonalPathPairwiseCutVertexSetExists
import Tablet.PolygonalPathRawStraightLineComplex
import Tablet.PolygonalPathSegmentSubdivisionDataExists

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathRawStraightLineComplexExists]
lemma PolygonalPathRawStraightLineComplexExists (γ : PolygonalPath) :
    Nonempty (PolygonalPathRawStraightLineComplex γ) := by
-- BODY
  rcases PolygonalPathPairwiseCutVertexSetExists γ with
    ⟨cutVertices, hcut_original, hcut_finite_pair, hcut_infinite_pair⟩
  let segmentSubdivision :=
    fun i (hi : i + 1 < γ.vertices.length)
        (hseg :
          γ.vertices[i]'(Nat.lt_of_succ_lt hi) ≠ γ.vertices[i + 1]'hi) =>
      PolygonalPathSegmentSubdivisionDataExists γ cutVertices hcut_original i hi hseg
  sorry
