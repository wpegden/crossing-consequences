import Tablet.FiniteControlDiskFamily
import Tablet.FinitePolygonalSet
import Tablet.OrderedRetainedSubarcFamily
import Tablet.PolygonalArc
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation
import Tablet.RetainedSubarcOffsetBoundaryTrim

open Classical
noncomputable section

-- [TABLET NODE: RetainedSubarcSideOffset]
lemma RetainedSubarcSideOffset
    (C : PolygonalArc) (K : FinitePolygonalSet)
    (H Bad Avoid Control : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
    (Dsk : FiniteControlDiskFamily C K H Bad Avoid Control)
    (R : OrderedRetainedSubarcFamily C K H Bad Avoid Control Dsk) :
    K.carrier = H →
      0 < ε →
      Set.Finite Bad →
        IsCompact Avoid →
          ∃ S : PolygonalSideStrips C,
          ∃ Side : Set (EuclideanSpace ℝ (Fin 2)),
          ∃ Piece : ℕ → PolygonalArc,
          ∃ leftGate rightGate : ℕ → EuclideanSpace ℝ (Fin 2),
            (Side = S.leftStrip ∨ Side = S.rightStrip) ∧
              (∀ i : ℕ,
                i ≤ R.n →
                  (Piece i).source = leftGate i ∧
                    (Piece i).target = rightGate i ∧
                      leftGate i ∈ Side ∧
                        rightGate i ∈ Side ∧
                          leftGate i ∉ Control ∧ rightGate i ∉ Control) ∧
                (∀ i : ℕ, i ≤ R.n → (Piece i).carrier ⊆ Side) ∧
                  (∀ i : ℕ, (hi : i < R.n) →
                    dist (rightGate i) (Dsk.center (R.gapDisk i hi)) =
                        Dsk.radius (R.gapDisk i hi) ∧
                      dist (leftGate (i + 1)) (Dsk.center (R.gapDisk i hi)) =
                        Dsk.radius (R.gapDisk i hi)) ∧
                    (∀ i : ℕ,
                      i ≤ R.n →
                        (Piece i).carrier ∩
                            (C.carrier ∪ H ∪ Bad ∪ Avoid) =
                          (∅ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
                      (∀ i : ℕ,
                        i ≤ R.n →
                          (Piece i).carrier ∩ Control =
                            (∅ : Set (EuclideanSpace ℝ (Fin 2)))) ∧
                        (∀ i j : ℕ,
                          i ≤ R.n →
                            j ≤ R.n →
                              i + 1 < j →
                                Disjoint (Piece i).carrier
                                  (Piece j).carrier) ∧
                          (∀ i : ℕ,
                            i ≤ R.n →
                              ∀ z : EuclideanSpace ℝ (Fin 2),
                                z ∈ (Piece i).carrier →
                                  ∃ c : EuclideanSpace ℝ (Fin 2),
                                    c ∈ C.carrier ∧ dist z c < ε) ∧
                            (∀ i : ℕ,
                              i ≤ R.n →
                                ∀ p : EuclideanSpace ℝ (Fin 2),
                                  p ∈ (R.Core i).carrier →
                                    ∃ z : EuclideanSpace ℝ (Fin 2),
                                      z ∈ (Piece i).carrier ∧ dist z p < ε) ∧
                              (∀ p : EuclideanSpace ℝ (Fin 2),
                                p ∈ C.relativeInterior \ Control →
                                  ∃ i : ℕ,
                                    i ≤ R.n ∧
                                      ∃ z : EuclideanSpace ℝ (Fin 2),
                                        z ∈ (Piece i).carrier ∧
                                          dist z p < ε) := by
-- BODY
  sorry
