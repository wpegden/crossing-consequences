import Tablet.PolygonalArc
import Tablet.PolygonalPathInGeneralPosition

open Classical
noncomputable section

-- [TABLET NODE: ArcCrossingGeneralPositionData]
lemma ArcCrossingGeneralPositionData
    (γ : PolygonalArc) (Γ : FinitePolygonalSet) (α : PolygonalPath) :
    Γ.carrier = γ.carrier →
      (∀ v : EuclideanSpace ℝ (Fin 2), v ∈ γ.vertices → v ∈ Γ.points) →
        PolygonalPathInGeneralPosition α Γ →
          Set.Finite (α.carrier ∩ γ.carrier) ∧
            ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ γ.vertices → v ∉ α.carrier := by
-- BODY
  intro hΓ hvertices hgp
  constructor
  · simpa [hΓ] using hgp.2.2.2.2
  · intro v hv
    exact hgp.2.1 v (hvertices v hv)
