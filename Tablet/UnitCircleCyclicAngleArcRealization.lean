import Tablet.UnitCircle
import Tablet.UnitCircleCyclicAngleData

open Classical
noncomputable section

-- [TABLET NODE: UnitCircleCyclicAngleArcRealization]
lemma UnitCircleCyclicAngleArcRealization
    (p : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (D : UnitCircleCyclicAngleData p S) :
    ∃ (carrier arcInterior :
        {x : EuclideanSpace ℝ (Fin 2) // x ∈ S} →
          Set (EuclideanSpace ℝ (Fin 2)))
      (γ :
        (x : {x : EuclideanSpace ℝ (Fin 2) // x ∈ S}) →
          Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2)),
      (∀ x,
        Continuous (γ x) ∧
          Function.Injective (γ x) ∧
            (∀ t, γ x t ∈ UnitCircle p) ∧
              γ x ⟨0, by simp⟩ = x.1 ∧
                γ x ⟨1, by simp⟩ = (D.succ x).1 ∧
                  carrier x = Set.range (γ x) ∧
                    arcInterior x =
                      Set.range
                        (fun t : {t : ℝ // 0 < t ∧ t < 1} =>
                          γ x ⟨t.1, ⟨le_of_lt t.2.1, le_of_lt t.2.2⟩⟩)) ∧
        (∀ x y : {y : EuclideanSpace ℝ (Fin 2) // y ∈ S},
          y.1 ∉ arcInterior x) ∧
          (∀ x y,
            x ≠ y → arcInterior x ∩ arcInterior y = ∅) := by
-- BODY
  sorry
