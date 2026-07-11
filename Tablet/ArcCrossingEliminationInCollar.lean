import Tablet.ArcCrossingAttachmentClearance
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
  by_cases hXempty :
      α.carrier ∩ γ.carrier = (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  · refine ⟨α, rfl, rfl, ?_⟩
    intro x hxα
    have hxK : x ∉ K := hαK hxα
    have hxγ : x ∉ γ.carrier := by
      intro hxγ
      have hxX : x ∈ α.carrier ∩ γ.carrier := ⟨hxα, hxγ⟩
      rw [hXempty] at hxX
      exact hxX
    intro hxUnion
    exact hxUnion.elim hxK hxγ
  have hXnonempty : (α.carrier ∩ γ.carrier).Nonempty :=
    Set.nonempty_iff_ne_empty.2 hXempty
  have htailClearance :
      (∃ ε : ℝ,
        0 < ε ∧
          (∀ x, x ∈ α.carrier ∩ γ.carrier → ε ≤ dist x γ.source) ∧
            IsCompact (γ.carrier ∩ {x | ε ≤ dist x γ.source}) ∧
              Disjoint (γ.carrier ∩ {x | ε ≤ dist x γ.source}) K) ∨
        (∃ ε : ℝ,
          0 < ε ∧
            (∀ x, x ∈ α.carrier ∩ γ.carrier → ε ≤ dist x γ.target) ∧
              IsCompact (γ.carrier ∩ {x | ε ≤ dist x γ.target}) ∧
                Disjoint (γ.carrier ∩ {x | ε ≤ dist x γ.target}) K) := by
    rcases hpendant with ⟨hγK, _hγtargetK⟩ | ⟨hγK, _hγsourceK⟩
    · exact Or.inl
        (ArcCrossingAttachmentClearance K γ α γ.source
          hγsource hXfinite hXnonempty hγK)
    · exact Or.inr
        (ArcCrossingAttachmentClearance K γ α γ.target
          hγtarget hXfinite hXnonempty hγK)
  sorry
