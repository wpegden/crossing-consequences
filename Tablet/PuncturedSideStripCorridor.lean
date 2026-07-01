import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PuncturedSideStripCorridor]
lemma PuncturedSideStripCorridor
    (C : PolygonalArc) (K : FinitePolygonalSet)
    (H Bad Avoid Control : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ) :
    K.carrier = H →
      0 < ε →
        Set.Finite Bad →
          IsCompact Avoid →
            IsOpen Control →
              (∃ p : EuclideanSpace ℝ (Fin 2),
                p ∈ C.relativeInterior \ Control) →
                C.carrier ∩ (H ∪ Bad ∪ Avoid) ⊆ Control →
                  (∀ p q : EuclideanSpace ℝ (Fin 2),
                    p ≠ q →
                      segment ℝ p q ⊆ C.carrier ∩ H →
                        False) →
                    ∃ n : ℕ,
                    ∃ Piece : ℕ → PolygonalArc,
                      0 < n ∧
                        (∀ i : ℕ,
                          i ≤ n →
                            (Piece i).carrier ∩
                                (C.carrier ∪ H ∪ Bad ∪ Avoid) =
                              (∅ :
                                Set (EuclideanSpace ℝ (Fin 2)))) ∧
                          (∀ i : ℕ,
                            i ≤ n →
                              (Piece i).carrier ∩ Control =
                                (∅ :
                                  Set (EuclideanSpace ℝ (Fin 2)))) ∧
                            (∀ i j : ℕ,
                              i ≤ n →
                                j ≤ n →
                                  i + 1 < j →
                                    Disjoint (Piece i).carrier
                                      (Piece j).carrier) ∧
                              (∀ i : ℕ,
                                i ≤ n →
                                  ∀ z : EuclideanSpace ℝ (Fin 2),
                                    z ∈ (Piece i).carrier →
                                      ∃ c : EuclideanSpace ℝ (Fin 2),
                                        c ∈ C.carrier ∧ dist z c < ε) ∧
                                (∀ p : EuclideanSpace ℝ (Fin 2),
                                  p ∈ C.relativeInterior \ Control →
                                    ∃ i : ℕ,
                                      i ≤ n ∧
                                        ∃ z : EuclideanSpace ℝ (Fin 2),
                                          z ∈ (Piece i).carrier ∧
                                            dist z p < ε) := by
-- BODY
  sorry
