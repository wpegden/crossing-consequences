import Tablet.PointLineConsecutivePairGraphData

open Classical
noncomputable section

-- [TABLET NODE: PointLineConsecutivePairGraphDataExists]
lemma PointLineConsecutivePairGraphDataExists
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset {ell : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) //
      IsAffineLine ell}) :
    Nonempty (PointLineConsecutivePairGraphData P L) := by
-- BODY
  sorry
