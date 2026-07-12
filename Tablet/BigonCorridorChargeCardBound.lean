import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: BigonCorridorChargeCardBound]
lemma BigonCorridorChargeCardBound
    (XA Xnew : Finset (EuclideanSpace ℝ (Fin 2)))
    (charge : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    (∀ z : EuclideanSpace ℝ (Fin 2), z ∈ Xnew → charge z ∈ XA) →
      (∀ z w : EuclideanSpace ℝ (Fin 2),
        z ∈ Xnew → w ∈ Xnew → charge z = charge w → z = w) →
        Xnew.card ≤ XA.card := by
-- BODY
  intro hmap hinj
  exact Finset.card_le_card_of_injOn charge
    (by
      intro z hz
      exact hmap z hz)
    (by
      intro z hz w hw hzw
      exact hinj z w hz hw hzw)
