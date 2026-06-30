import Tablet.IsAffineLine
import Tablet.SzemerediTrotter

open Classical
open scoped Real
noncomputable section

-- [TABLET NODE: RichLinesBound]
theorem RichLinesBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ),
        2 ≤ k → (k : ℝ) ≤ Real.sqrt (P.card : ℝ) →
          ∃ L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))),
            (∀ ℓ, ℓ ∈ L ↔ IsAffineLine ℓ ∧
              k ≤ (P.filter (fun p => p ∈ ℓ)).card) ∧
            (L.card : ℝ) ≤ C * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
-- BODY
  sorry
