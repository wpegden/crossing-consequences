import Tablet.FiniteWalkCycleErasure
import Tablet.PolygonalPathRawStraightLineComplex
import Tablet.PolygonalPathStraightLineComplex

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathStraightLineComplexOfRaw]
lemma PolygonalPathStraightLineComplexOfRaw
    (γ : PolygonalPath) (R : PolygonalPathRawStraightLineComplex γ) :
    γ.source ≠ γ.target →
      Nonempty (PolygonalPathStraightLineComplex γ) := by
-- BODY
  sorry
