import Tablet.FiniteControlDiskFamily
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: FiniteControlDiskRetainedSubarcs]
lemma FiniteControlDiskRetainedSubarcs
    (C : PolygonalArc) (K : FinitePolygonalSet)
    (H Bad Avoid Control : Set (EuclideanSpace ℝ (Fin 2)))
    (Dsk : FiniteControlDiskFamily C K H Bad Avoid Control) :
    K.carrier = H →
      Set.Finite Bad →
        IsCompact Avoid →
          (∀ p q : EuclideanSpace ℝ (Fin 2),
            p ≠ q →
              segment ℝ p q ⊆ C.carrier ∩ H →
                False) →
            ∃ n : ℕ,
            ∃ Core : ℕ → PolygonalArc,
              0 < n ∧
                (∀ i : ℕ,
                  i ≤ n →
                    (Core i).carrier ⊆ C.relativeInterior \ Control) ∧
                  (∀ i : ℕ,
                    i ≤ n →
                      (Core i).carrier ∩ (H ∪ Bad ∪ Avoid) =
                        (∅ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
                    (∀ i : ℕ,
                      i ≤ n →
                        IsCompact (Core i).carrier) ∧
                      (∀ i : ℕ,
                        i ≤ n →
                          ∃ a b : EuclideanSpace ℝ (Fin 2),
                            a ≠ b ∧ (Core i).carrier = segment ℝ a b) ∧
                        (∀ i j : ℕ,
                          i ≤ n →
                            j ≤ n →
                              i + 1 < j →
                                Disjoint (Core i).carrier (Core j).carrier) ∧
                          (∀ p : EuclideanSpace ℝ (Fin 2),
                            p ∈ C.relativeInterior \ Control →
                              ∃ i : ℕ, i ≤ n ∧ p ∈ (Core i).carrier) := by
-- BODY
  sorry
