import Tablet.PointLineConsecutivePairLineFamilyData

open Classical
noncomputable section

-- [TABLET NODE: PointLineConsecutivePairLineFamilyDataExists]
lemma PointLineConsecutivePairLineFamilyDataExists
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset {ell : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) //
      IsAffineLine ell}) :
    Nonempty (PointLineConsecutivePairLineFamilyData P L) := by
-- BODY
  sorry
