import Tablet.PlanarRot90ConeAvoidsRay

open Classical
noncomputable section

-- [TABLET NODE: PlanarRot90ConeAvoidsFiniteRays]
lemma PlanarRot90ConeAvoidsFiniteRays
    (directions : Finset (EuclideanSpace ℝ (Fin 2)))
    (d : EuclideanSpace ℝ (Fin 2)) :
    d ≠ 0 →
      (∀ v ∈ directions, ¬ ∃ a : ℝ, 0 < a ∧ v = a • d) →
        ∃ κ : ℝ, 0 < κ ∧
          ∀ v ∈ directions, ∀ c t s : ℝ,
            0 ≤ c → 0 < t → |s| < κ * t →
              c • v ≠ t • d + s • PlanarRot90 d := by
-- BODY
  intro hd hnot
  sorry
