import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: PositiveSeparation]
lemma PositiveSeparation {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAc : IsCompact A) (hBc : IsCompact B)
    (hdisj : Disjoint A B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a, a ∈ A → ∀ b, b ∈ B → δ ≤ dist a b := by
-- BODY
  sorry
