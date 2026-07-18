import Tablet.GeometricArcDrawing
import Tablet.PointLineConsecutivePairGraphData

open Classical
noncomputable section

-- [TABLET NODE: PointLineConsecutivePairStraightDrawing]
lemma PointLineConsecutivePairStraightDrawing
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset {ell : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) //
      IsAffineLine ell}}
    (A : PointLineConsecutivePairGraphData P L) :
    ∃ D : GeometricArcDrawing A.graph,
      D.localPairCount ≤ A.retainedLines.card ^ 2 := by
-- BODY
  sorry
