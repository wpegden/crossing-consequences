import Tablet.ArcCrossingAttachmentClearance
import Tablet.ArcCrossingLocalSideApproaches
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
              Disjoint (γ.carrier ∩ {x | ε ≤ dist x γ.source}) K ∧
                γ.carrier ∩ K = ({γ.source} : Set (EuclideanSpace ℝ (Fin 2)))) ∨
        (∃ ε : ℝ,
          0 < ε ∧
            (∀ x, x ∈ α.carrier ∩ γ.carrier → ε ≤ dist x γ.target) ∧
              IsCompact (γ.carrier ∩ {x | ε ≤ dist x γ.target}) ∧
                Disjoint (γ.carrier ∩ {x | ε ≤ dist x γ.target}) K ∧
                  γ.carrier ∩ K = ({γ.target} : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rcases hpendant with ⟨hγK, _hγtargetK⟩ | ⟨hγK, _hγsourceK⟩
    · obtain ⟨ε, hεpos, hcrossAway, htailCompact, htailDisjoint⟩ :=
        ArcCrossingAttachmentClearance K γ α γ.source
          hγsource hXfinite hXnonempty hγK
      exact Or.inl
        ⟨ε, hεpos, hcrossAway, htailCompact, htailDisjoint, hγK⟩
    · obtain ⟨ε, hεpos, hcrossAway, htailCompact, htailDisjoint⟩ :=
        ArcCrossingAttachmentClearance K γ α γ.target
          hγtarget hXfinite hXnonempty hγK
      exact Or.inr
        ⟨ε, hεpos, hcrossAway, htailCompact, htailDisjoint, hγK⟩
  rcases htailClearance with hsourceClearance | htargetClearance
  · rcases hsourceClearance with
      ⟨ε, hεpos, hcrossAway, _htailCompact, _htailDisjoint, hγKsource⟩
    let Kfar : Set (EuclideanSpace ℝ (Fin 2)) :=
      K ∩ {z | ε / 2 ≤ dist z γ.source}
    have hKfarCompact : IsCompact Kfar := by
      have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 2) |
          ε / 2 ≤ dist z γ.source} := by
        exact isClosed_le continuous_const (continuous_id.dist continuous_const)
      simpa [Kfar] using hK.inter_right hclosed
    have hKfarDisjointCarrier : Disjoint Kfar γ.carrier := by
      rw [Set.disjoint_left]
      intro z hzKfar hzγ
      have hzγK : z ∈ γ.carrier ∩ K := ⟨hzγ, hzKfar.1⟩
      have hzSourceMem :
          z ∈ ({γ.source} : Set (EuclideanSpace ℝ (Fin 2))) := by
        simpa [hγKsource] using hzγK
      have hzSource : z = γ.source := by
        simpa using hzSourceMem
      have hzAway : ε / 2 ≤ dist z γ.source := hzKfar.2
      rw [hzSource, dist_self] at hzAway
      linarith
    obtain ⟨S, hSfar⟩ :=
      (PolygonalArcCollar.{0} γ Kfar hKfarCompact hKfarDisjointCarrier).1
    have hcrossAwayFar :
        ∀ x, x ∈ α.carrier ∩ γ.carrier → ε / 2 ≤ dist x γ.source := by
      intro x hx
      have hxAway := hcrossAway x hx
      linarith
    have hcrossLocalSideApproaches :
        ∀ x, x ∈ α.carrier ∩ γ.carrier →
          (∀ r > 0, ∃ y,
            y ∈ S.leftStrip ∧ y ∈ Metric.ball x r ∧
              y ∈ (K ∪ γ.carrier)ᶜ) ∧
          (∀ r > 0, ∃ y,
            y ∈ S.rightStrip ∧ y ∈ Metric.ball x r ∧
              y ∈ (K ∪ γ.carrier)ᶜ) := by
      intro x hx
      have hxrel : x ∈ γ.relativeInterior := by
        rw [γ.relativeInterior_eq]
        refine ⟨hx.2, ?_⟩
        intro hxend
        have hxend' : x = γ.source ∨ x = γ.target := by
          simpa using hxend
        rcases hxend' with hxs | hxt
        · exact hγsource (by simpa [hxs] using hx.1)
        · exact hγtarget (by simpa [hxt] using hx.1)
      exact ArcCrossingLocalSideApproaches K γ S γ.source x ε hεpos
        (by simpa [Kfar] using hSfar) hxrel (hcrossAway x hx)
    sorry
  · rcases htargetClearance with
      ⟨ε, hεpos, hcrossAway, _htailCompact, _htailDisjoint, hγKtarget⟩
    let Kfar : Set (EuclideanSpace ℝ (Fin 2)) :=
      K ∩ {z | ε / 2 ≤ dist z γ.target}
    have hKfarCompact : IsCompact Kfar := by
      have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin 2) |
          ε / 2 ≤ dist z γ.target} := by
        exact isClosed_le continuous_const (continuous_id.dist continuous_const)
      simpa [Kfar] using hK.inter_right hclosed
    have hKfarDisjointCarrier : Disjoint Kfar γ.carrier := by
      rw [Set.disjoint_left]
      intro z hzKfar hzγ
      have hzγK : z ∈ γ.carrier ∩ K := ⟨hzγ, hzKfar.1⟩
      have hzTargetMem :
          z ∈ ({γ.target} : Set (EuclideanSpace ℝ (Fin 2))) := by
        simpa [hγKtarget] using hzγK
      have hzTarget : z = γ.target := by
        simpa using hzTargetMem
      have hzAway : ε / 2 ≤ dist z γ.target := hzKfar.2
      rw [hzTarget, dist_self] at hzAway
      linarith
    obtain ⟨S, hSfar⟩ :=
      (PolygonalArcCollar.{0} γ Kfar hKfarCompact hKfarDisjointCarrier).1
    have hcrossAwayFar :
        ∀ x, x ∈ α.carrier ∩ γ.carrier → ε / 2 ≤ dist x γ.target := by
      intro x hx
      have hxAway := hcrossAway x hx
      linarith
    have hcrossLocalSideApproaches :
        ∀ x, x ∈ α.carrier ∩ γ.carrier →
          (∀ r > 0, ∃ y,
            y ∈ S.leftStrip ∧ y ∈ Metric.ball x r ∧
              y ∈ (K ∪ γ.carrier)ᶜ) ∧
          (∀ r > 0, ∃ y,
            y ∈ S.rightStrip ∧ y ∈ Metric.ball x r ∧
              y ∈ (K ∪ γ.carrier)ᶜ) := by
      intro x hx
      have hxrel : x ∈ γ.relativeInterior := by
        rw [γ.relativeInterior_eq]
        refine ⟨hx.2, ?_⟩
        intro hxend
        have hxend' : x = γ.source ∨ x = γ.target := by
          simpa using hxend
        rcases hxend' with hxs | hxt
        · exact hγsource (by simpa [hxs] using hx.1)
        · exact hγtarget (by simpa [hxt] using hx.1)
      exact ArcCrossingLocalSideApproaches K γ S γ.target x ε hεpos
        (by simpa [Kfar] using hSfar) hxrel (hcrossAway x hx)
    sorry
