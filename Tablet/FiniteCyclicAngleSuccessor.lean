import Mathlib.Tactic
import Mathlib.Algebra.Group.Fin.Basic
import Tablet.Preamble

open Classical
open scoped Fin.NatCast
noncomputable section

-- [TABLET NODE: FiniteCyclicAngleSuccessor]
lemma FiniteCyclicAngleSuccessor {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι]
    (θ : ι → ℝ)
    (hθ_mem : ∀ i : ι, 0 ≤ θ i ∧ θ i < 2 * Real.pi)
    (hθ_inj : Function.Injective θ) :
    ∃ clockwiseNext : Equiv.Perm ι,
      ∃ clockwiseTurn : ι → ι → ℝ,
        (∀ i j : ι,
          clockwiseTurn i j =
            if j = i then 2 * Real.pi
            else if θ j < θ i then θ i - θ j
            else θ i - θ j + 2 * Real.pi) ∧
        (∀ i j : ι, 0 < clockwiseTurn i j) ∧
        (∀ i j : ι, clockwiseTurn i j ≤ 2 * Real.pi) ∧
        (∀ i j : ι, clockwiseTurn i j = 2 * Real.pi ↔ j = i) ∧
        (∀ i j : ι, j ≠ i →
          clockwiseTurn i (clockwiseNext i) ≤ clockwiseTurn i j) ∧
        (∀ i j : ι, j ≠ i → j ≠ clockwiseNext i →
          clockwiseTurn i (clockwiseNext i) < clockwiseTurn i j) ∧
        (∀ i : ι, clockwiseNext i = i ↔ ∀ j : ι, j = i) ∧
        (∀ i : ι, ∀ α : ℝ,
          0 ≤ α → α < 2 * Real.pi →
            0 <
              (if α = θ i then 2 * Real.pi
               else if α < θ i then θ i - α
               else θ i - α + 2 * Real.pi) →
            (if α = θ i then 2 * Real.pi
             else if α < θ i then θ i - α
             else θ i - α + 2 * Real.pi) <
              clockwiseTurn i (clockwiseNext i) →
            ∀ j : ι, θ j ≠ α) ∧
        (∀ α : ℝ,
          0 ≤ α → α < 2 * Real.pi →
            (∀ j : ι, θ j ≠ α) →
              ∃ i : ι,
                0 <
                  (if α = θ i then 2 * Real.pi
                   else if α < θ i then θ i - α
                   else θ i - α + 2 * Real.pi) ∧
                (if α = θ i then 2 * Real.pi
                 else if α < θ i then θ i - α
                 else θ i - α + 2 * Real.pi) <
                  clockwiseTurn i (clockwiseNext i)) := by
-- BODY
  sorry
