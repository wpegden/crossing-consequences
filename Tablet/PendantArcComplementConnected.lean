import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar

open Classical
noncomputable section

-- [TABLET NODE: PendantArcComplementConnected]
lemma PendantArcComplementConnected (K : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : PolygonalArc) :
    (∃ p : EuclideanSpace ℝ (Fin 2), p ∈ K ∧ γ.source = p) →
      ∃ U : Set (EuclideanSpace ℝ (Fin 2)), U.Nonempty := by
-- BODY
  sorry
