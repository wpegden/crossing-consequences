import Tablet.FinitePolygonalSet
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.PolygonalArcCollar
import Tablet.PolygonalPathInGeneralPosition
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: ArcCrossingEliminationInCollar]
lemma ArcCrossingEliminationInCollar
    (K : Set (EuclideanSpace ℝ (Fin 2))) (γ : PolygonalArc)
    (Γ : FinitePolygonalSet) (α : PolygonalPath) :
    IsCompact K →
      Γ.carrier = γ.carrier →
        (∀ v : EuclideanSpace ℝ (Fin 2), v ∈ γ.vertices → v ∈ Γ.points) →
          α.carrier ⊆ Kᶜ →
            α.source ∈ (K ∪ γ.carrier)ᶜ →
              α.target ∈ (K ∪ γ.carrier)ᶜ →
                γ.source ∉ α.carrier →
                  γ.target ∉ α.carrier →
                    PolygonalPathInGeneralPosition α Γ →
                      ((γ.carrier ∩ K =
                          ({γ.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                            γ.target ∉ K) ∨
                        (γ.carrier ∩ K =
                          ({γ.target} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                            γ.source ∉ K)) →
                        ∃ α' : PolygonalPath,
                          α'.source = α.source ∧
                            α'.target = α.target ∧
                              α'.carrier ⊆ (K ∪ γ.carrier)ᶜ := by
-- BODY
  intro hK hΓ hvertices hαK hαsource hαtarget hγsource hγtarget hgp hpendant
  have hXfinite : Set.Finite (α.carrier ∩ γ.carrier) := by
    simpa [hΓ] using hgp.2.2.2.2
  have hverticesAvoid : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ γ.vertices → v ∉ α.carrier :=
    fun v hv => hgp.2.1 v (hvertices v hv)
  sorry
