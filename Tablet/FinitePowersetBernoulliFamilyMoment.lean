import Tablet.FinitePowersetBernoulliSupersetWeight

open Classical
noncomputable section

-- [TABLET NODE: FinitePowersetBernoulliFamilyMoment]
lemma FinitePowersetBernoulliFamilyMoment {α ι : Type*}
    (S : Finset α) (I : Finset ι) (support : ι → Finset α)
    (hsupport : ∀ i ∈ I, support i ⊆ S) (p : ℝ) :
    ∑ X ∈ S.powerset,
        p ^ X.card * (1 - p) ^ (S \ X).card *
          ((I.filter fun i => support i ⊆ X).card : ℝ) =
      ∑ i ∈ I, p ^ (support i).card := by
-- BODY
  classical
  calc
    (∑ X ∈ S.powerset,
        p ^ X.card * (1 - p) ^ (S \ X).card *
          ((I.filter fun i => support i ⊆ X).card : ℝ)) =
        ∑ X ∈ S.powerset,
          ∑ i ∈ I,
            if support i ⊆ X then
              p ^ X.card * (1 - p) ^ (S \ X).card
            else 0 := by
      apply Finset.sum_congr rfl
      intro X _hX
      rw [Finset.natCast_card_filter]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _hi
      split_ifs <;> ring
    _ = ∑ i ∈ I,
          ∑ X ∈ S.powerset,
            if support i ⊆ X then
              p ^ X.card * (1 - p) ^ (S \ X).card
            else 0 := by
      rw [Finset.sum_comm]
    _ = ∑ i ∈ I, p ^ (support i).card := by
      apply Finset.sum_congr rfl
      intro i hi
      exact FinitePowersetBernoulliSupersetWeight S (support i)
        (hsupport i hi) p
