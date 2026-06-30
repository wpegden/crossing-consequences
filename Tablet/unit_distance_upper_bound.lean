import Tablet.UnitCircleIncidenceDoubleCount
import Tablet.UnitCirclesIntersectionsAtMostTwo
import Tablet.UnitDistanceGraphEdgesCount

open scoped Real

-- [TABLET NODE: unit_distance_upper_bound]
theorem unit_distance_upper_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
        (unitDist P : ℝ) ≤ C * (P.card : ℝ) ^ ((4 : ℝ) / 3) := by
-- BODY
  sorry
