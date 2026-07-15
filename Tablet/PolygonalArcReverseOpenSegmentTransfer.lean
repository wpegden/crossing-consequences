import Tablet.PolygonalArcReverse
import Mathlib.Tactic

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcReverseOpenSegmentTransfer]
lemma PolygonalArcReverseOpenSegmentTransfer
    (Q : PolygonalArc) (z : EuclideanSpace ℝ (Fin 2))
    (i : ℕ) (hi : i + 1 < Q.vertices.length)
    (hz : z ∈ openSegment ℝ Q.vertices[i] Q.vertices[i + 1]) :
    ∃ j : ℕ, ∃ hj : j + 1 < (PolygonalArcReverse Q).vertices.length,
      z ∈ openSegment ℝ (PolygonalArcReverse Q).vertices[j]
          (PolygonalArcReverse Q).vertices[j + 1] ∧
        (PolygonalArcReverse Q).vertices[j + 1] -
            (PolygonalArcReverse Q).vertices[j] =
          -(Q.vertices[i + 1] - Q.vertices[i]) := by
-- BODY
  let j := Q.vertices.length - 2 - i
  have hj : j + 1 < (PolygonalArcReverse Q).vertices.length := by
    dsimp [j, PolygonalArcReverse]
    simp
    omega
  have hleft : (PolygonalArcReverse Q).vertices[j] = Q.vertices[i + 1] := by
    dsimp [PolygonalArcReverse, j]
    have hidx : Q.vertices.length - 1 - (Q.vertices.length - 2 - i) = i + 1 := by
      omega
    simpa [hidx] using
      (List.getElem_reverse (l := Q.vertices)
        (i := Q.vertices.length - 2 - i) (h := by simp; omega))
  have hright : (PolygonalArcReverse Q).vertices[j + 1] = Q.vertices[i] := by
    dsimp [PolygonalArcReverse, j]
    have hidx : Q.vertices.length - 1 - (Q.vertices.length - 2 - i + 1) = i := by
      omega
    simpa [hidx] using
      (List.getElem_reverse (l := Q.vertices)
        (i := Q.vertices.length - 2 - i + 1) (h := by simp; omega))
  refine ⟨j, hj, ?_, ?_⟩
  · simpa [hleft, hright, openSegment_symm ℝ] using hz
  · rw [hleft, hright]
    module
