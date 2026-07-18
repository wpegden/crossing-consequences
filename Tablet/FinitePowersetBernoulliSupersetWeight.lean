import Tablet.Preamble
import Mathlib.Algebra.BigOperators.Ring.Finset

open Classical
noncomputable section

-- [TABLET NODE: FinitePowersetBernoulliSupersetWeight]
lemma FinitePowersetBernoulliSupersetWeight {α : Type*}
    (S A : Finset α) (hAS : A ⊆ S) (p : ℝ) :
    ∑ X ∈ S.powerset,
        (if A ⊆ X then
          p ^ X.card * (1 - p) ^ (S \ X).card
        else 0) =
      p ^ A.card := by
-- BODY
  classical
  have hexpand := Finset.prod_add
    (fun _ : α => p)
    (fun a : α => if a ∈ A then 0 else 1 - p) S
  calc
    (∑ X ∈ S.powerset,
        (if A ⊆ X then
          p ^ X.card * (1 - p) ^ (S \ X).card
        else 0)) =
        ∑ X ∈ S.powerset,
          (∏ _a ∈ X, p) *
            ∏ a ∈ S \ X, (if a ∈ A then 0 else 1 - p) := by
      apply Finset.sum_congr rfl
      intro X hX
      have hXS : X ⊆ S := Finset.mem_powerset.mp hX
      split_ifs with hAX
      · congr 1
        · exact (Finset.prod_const p).symm
        symm
        apply Finset.prod_eq_pow_card
        intro a ha
        simp only [Finset.mem_sdiff] at ha
        have haNotA : a ∉ A := fun haA => ha.2 (hAX haA)
        rw [if_neg haNotA]
      · obtain ⟨a, haA, haX⟩ : ∃ a, a ∈ A ∧ a ∉ X := by
          simpa [Finset.subset_iff] using hAX
        have haSX : a ∈ S \ X := Finset.mem_sdiff.mpr ⟨hAS haA, haX⟩
        have haZero : (if a ∈ A then (0 : ℝ) else 1 - p) = 0 := if_pos haA
        rw [Finset.prod_eq_zero haSX haZero]
        simp
    _ = ∏ a ∈ S, (p + if a ∈ A then 0 else 1 - p) := hexpand.symm
    _ = ∏ a ∈ A, (p + if a ∈ A then 0 else 1 - p) := by
      symm
      apply Finset.prod_subset hAS
      intro a _haS haA
      rw [if_neg haA]
      ring
    _ = p ^ A.card := by
      apply Finset.prod_eq_pow_card
      intro a haA
      rw [if_pos haA]
      ring
