import Tablet.PolygonalArc
import Tablet.PolygonallyPathConnected
import Tablet.PolygonalArcCollar
import Tablet.FinitePolygonalPerturbation

open Classical
noncomputable section

-- [TABLET NODE: PendantArcComplementConnected]
lemma PendantArcComplementConnected (K : Set (EuclideanSpace ℝ (Fin 2)))
    (γ : PolygonalArc) :
    IsCompact K →
      PolygonallyPathConnected Kᶜ →
        ((γ.carrier ∩ K = ({γ.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            γ.target ∉ K) ∨
          (γ.carrier ∩ K = ({γ.target} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            γ.source ∉ K)) →
          PolygonallyPathConnected (K ∪ γ.carrier)ᶜ := by
-- BODY
  sorry
