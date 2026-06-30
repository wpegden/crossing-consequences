import Tablet.UnitCircle

open Classical
noncomputable section

-- [TABLET NODE: UnitCirclesIntersectionsAtMostTwo]
lemma UnitCirclesIntersectionsAtMostTwo (a b : EuclideanSpace ℝ (Fin 2)) (hab : a ≠ b) :
    {x : EuclideanSpace ℝ (Fin 2) | x ∈ UnitCircle a ∧ x ∈ UnitCircle b}.Finite ∧
      ({x : EuclideanSpace ℝ (Fin 2) | x ∈ UnitCircle a ∧ x ∈ UnitCircle b}.ncard) ≤ 2 := by
-- BODY
  sorry
