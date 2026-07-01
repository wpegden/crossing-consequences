import Tablet.FiniteControlDiskFamily
import Tablet.FiniteControlDiskRetainedSubarcs
import Tablet.OrderedRetainedSubarcFamily
import Tablet.RetainedSubarcSideOffset

open Classical
noncomputable section

-- [TABLET NODE: PuncturedSideStripCorridor]
lemma PuncturedSideStripCorridor
    (C : PolygonalArc) (K : FinitePolygonalSet)
    (H Bad Avoid Control : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (Dsk : FiniteControlDiskFamily C K H Bad Avoid Control) :
    K.carrier = H →
      0 < ε →
        Set.Finite Bad →
          IsCompact Avoid →
            (∀ p q : EuclideanSpace ℝ (Fin 2),
              p ≠ q →
                segment ℝ p q ⊆ C.carrier ∩ H →
                  False) →
              ∃ S : PolygonalSideStrips C,
              ∃ Side : Set (EuclideanSpace ℝ (Fin 2)),
              ∃ n : ℕ,
              ∃ Core : ℕ → PolygonalArc,
              ∃ Piece : ℕ → PolygonalArc,
              ∃ leftGate rightGate : ℕ → EuclideanSpace ℝ (Fin 2),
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
                                  Disjoint (Core i).carrier
                                    (Core j).carrier) ∧
                            (∀ p : EuclideanSpace ℝ (Fin 2),
                              p ∈ C.relativeInterior \ Control →
                                ∃ i : ℕ, i ≤ n ∧ p ∈ (Core i).carrier) ∧
                              (Side = S.leftStrip ∨ Side = S.rightStrip) ∧
                                (∀ i : ℕ,
                                  i ≤ n →
                                    (Piece i).source = leftGate i ∧
                                      (Piece i).target = rightGate i ∧
                                        leftGate i ∈ Side ∧
                                          rightGate i ∈ Side ∧
                                            leftGate i ∉ Control ∧
                                              rightGate i ∉ Control) ∧
                                  (∀ i : ℕ,
                                    i ≤ n →
                                      (Piece i).carrier ⊆ Side) ∧
                                    (∀ i : ℕ,
                                      i < n →
                                        ∃ d : Dsk.index,
                                          dist (rightGate i) (Dsk.center d) =
                                              Dsk.radius d ∧
                                            dist (leftGate (i + 1))
                                                (Dsk.center d) =
                                              Dsk.radius d) ∧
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
                                                Set
                                                  (EuclideanSpace ℝ (Fin 2)))) ∧
                                          (∀ i j : ℕ,
                                            i ≤ n →
                                              j ≤ n →
                                                i + 1 < j →
                                                  Disjoint (Piece i).carrier
                                                    (Piece j).carrier) ∧
                                            (∀ i : ℕ,
                                              i ≤ n →
                                                ∀ z :
                                                  EuclideanSpace ℝ (Fin 2),
                                                  z ∈ (Piece i).carrier →
                                                    ∃ c :
                                                      EuclideanSpace ℝ (Fin 2),
                                                      c ∈ C.carrier ∧
                                                        dist z c < ε) ∧
                                              (∀ i : ℕ,
                                                i ≤ n →
                                                  ∀ p :
                                                    EuclideanSpace ℝ (Fin 2),
                                                    p ∈ (Core i).carrier →
                                                      ∃ z :
                                                        EuclideanSpace ℝ
                                                          (Fin 2),
                                                        z ∈ (Piece i).carrier ∧
                                                          dist z p < ε) ∧
                                                (∀ p :
                                                  EuclideanSpace ℝ (Fin 2),
                                                  p ∈
                                                      C.relativeInterior \
                                                        Control →
                                                    ∃ i : ℕ,
                                                      i ≤ n ∧
                                                        ∃ z :
                                                          EuclideanSpace ℝ
                                                            (Fin 2),
                                                          z ∈
                                                              (Piece i).carrier ∧
                                                            dist z p < ε) := by
-- BODY
  sorry
