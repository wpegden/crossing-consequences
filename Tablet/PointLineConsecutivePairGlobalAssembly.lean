import Tablet.LineIncidences
import Tablet.PointLineConsecutivePairGraphData
import Tablet.PointLineConsecutivePairLineFamilyData

open Classical
noncomputable section

-- [TABLET NODE: PointLineConsecutivePairGlobalAssembly]
lemma PointLineConsecutivePairGlobalAssembly
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    {L : Finset {ell : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) //
      IsAffineLine ell}}
    (A : PointLineConsecutivePairLineFamilyData P L) :
    Nonempty (PointLineConsecutivePairGraphData P L) := by
-- BODY
  sorry
