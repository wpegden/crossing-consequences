import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: StraightSegmentDiskOffsetGate]
lemma StraightSegmentDiskOffsetGate
    (a b c ν : EuclideanSpace ℝ (Fin 2)) (r η : ℝ) :
    a ≠ b →
      0 < r →
        0 < η →
          ‖ν‖ = 1 →
            inner ℝ ν (b - a) = 0 →
              dist b c = r →
                (segment ℝ a b ∩
                    {z : EuclideanSpace ℝ (Fin 2) | dist z c < r} =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2)))) →
                  (segment ℝ a b ∩
                      {z : EuclideanSpace ℝ (Fin 2) | dist z c ≤ r} ⊆
                    ({b} : Set (EuclideanSpace ℝ (Fin 2)))) →
                    (∃ δ : ℝ,
                      0 < δ ∧
                        ∀ t : ℝ,
                          0 < t →
                            t ≤ δ →
                              dist (b + t • (b - a)) c < r) →
                      ∃ ε : ℝ,
                        0 < ε ∧
                          ε < η ∧
                            ∀ ρ : ℝ,
                              0 < ρ →
                                ρ < ε →
                                  ∃ τ : ℝ,
                                  ∃ gate : EuclideanSpace ℝ (Fin 2),
                                    |τ| < η ∧
                                      gate = b + τ • (b - a) + ρ • ν ∧
                                        dist gate c = r ∧
                                          dist gate b < η ∧
                                            (segment ℝ (a + ρ • ν) gate ∩
                                                {z : EuclideanSpace ℝ (Fin 2) |
                                                  dist z c < r} =
                                              (∅ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
                                              (∀ z : EuclideanSpace ℝ (Fin 2),
                                                z ∈ segment ℝ (a + ρ • ν) gate →
                                                  ∃ p : EuclideanSpace ℝ (Fin 2),
                                                    p ∈ segment ℝ a b ∧
                                                      dist z p < η) ∧
                                                (∀ p : EuclideanSpace ℝ (Fin 2),
                                                  p ∈ segment ℝ a b →
                                                    ∃ z :
                                                      EuclideanSpace ℝ (Fin 2),
                                                      z ∈
                                                          segment ℝ
                                                            (a + ρ • ν) gate ∧
                                                        dist z p < η) := by
-- BODY
  sorry
