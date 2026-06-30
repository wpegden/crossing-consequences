import Tablet.IsAffineLine
import Tablet.LineIncidences
import Tablet.SzemerediTrotter

open Classical
open scoped Real
noncomputable section

-- [TABLET NODE: RichLinesBound]
theorem RichLinesBound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ),
        2 ≤ k → (k : ℝ) ≤ Real.sqrt (P.card : ℝ) →
          ∃ L : Finset {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) // IsAffineLine ℓ},
            (∀ ℓ, ℓ ∈ L ↔
              k ≤ (P.filter (fun p =>
                p ∈ (ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))))).card) ∧
            (L.card : ℝ) ≤ C * (P.card : ℝ) ^ 2 / (k : ℝ) ^ 3 := by
-- BODY
  sorry
