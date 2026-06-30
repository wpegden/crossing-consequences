import Tablet.IsAffineLine
import Tablet.LineIncidences
import Tablet.CrossingLemma

open scoped Real

-- [TABLET NODE: SzemerediTrotter]
theorem SzemerediTrotter :
    ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset (EuclideanSpace ℝ (Fin 2)))
        (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))),
        (∀ ℓ ∈ L, IsAffineLine ℓ) →
          (LineIncidences P L : ℝ) ≤
            C * (((P.card : ℝ) * (L.card : ℝ)) ^ ((2 : ℝ) / 3) +
              (P.card : ℝ) + (L.card : ℝ)) := by
-- BODY
  sorry
