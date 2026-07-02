import Tablet.UnitCircle
import Tablet.UnitCircleCyclicAngleData

open Classical
noncomputable section

-- [TABLET NODE: UnitCircleCyclicAngleOrder]
lemma UnitCircleCyclicAngleOrder
    (p : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : (↑S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ UnitCircle p)
    (hcard : 3 ≤ S.card) :
    Nonempty (UnitCircleCyclicAngleData p S) := by
-- BODY
  sorry
