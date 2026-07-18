import Tablet.PointLineConsecutivePairGraphData
import Tablet.PointLineConsecutivePairGlobalAssembly
import Tablet.PointLineConsecutivePairLineFamilyDataExists

open Classical
noncomputable section

-- [TABLET NODE: PointLineConsecutivePairGraphDataExists]
lemma PointLineConsecutivePairGraphDataExists
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset {ell : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) //
      IsAffineLine ell}) :
    Nonempty (PointLineConsecutivePairGraphData P L) := by
-- BODY
  obtain ⟨A⟩ := PointLineConsecutivePairLineFamilyDataExists P L
  exact PointLineConsecutivePairGlobalAssembly A
