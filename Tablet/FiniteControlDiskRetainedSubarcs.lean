import Tablet.FiniteControlDiskFamily
import Tablet.OrderedRetainedSubarcFamily
import Tablet.PolygonalArc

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
            ∃ R : OrderedRetainedSubarcFamily C K H Bad Avoid Control Dsk,
              True := by
-- BODY
  sorry
