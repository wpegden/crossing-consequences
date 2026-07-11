import Tablet.ArcCrossingAttachmentClearance
import Tablet.ArcCrossingCollarBridgeData
import Tablet.ArcCrossingFirstSegmentPrefixPoint
import Tablet.ArcCrossingFirstSegmentIndex
import Tablet.ArcCrossingOrderedTailArc
import Tablet.ArcCrossingOrientedCrossingData
import Tablet.ArcCrossingTailSourcePrefixData
import Tablet.ArcCrossingTerminalSlitDiskData
import Tablet.ComplementComponent
import Tablet.FinitePolygonalSet
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.PlanarSlitDiskEndpointConesAvoidRay
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollarCompatibleOrientedTubeData
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcCollarOrientedSeparatedTubeData
import Tablet.PolygonalArcCollarSeparatedTubeData
import Tablet.PolygonalArcCollarVertexLocalPieceData
import Tablet.PolygonalArcEndpointIsolation
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcInitialEndpointCone
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcReverse
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalArcTerminalEndpointLeftCone
import Tablet.PolygonalPathInGeneralPosition
import Tablet.PolygonallyPathConnected
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: ArcCrossingBypassRegionData]
lemma ArcCrossingBypassRegionData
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
                        (α.carrier ∩ γ.carrier).Nonempty →
                          ∃ (W : Set (EuclideanSpace ℝ (Fin 2)))
                            (cutBefore cutAfter :
                              ∀ (i : ℕ), i + 1 < α.vertices.length →
                                EuclideanSpace ℝ (Fin 2) →
                                  EuclideanSpace ℝ (Fin 2)),
                            W ⊆ (K ∪ γ.carrier)ᶜ ∧
                              PolygonallyPathConnected W ∧
                                (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                                    (x : EuclideanSpace ℝ (Fin 2)),
                                    x ∈ openSegment ℝ α.vertices[i]
                                        α.vertices[i + 1] →
                                      x ∈ γ.carrier →
                                        cutBefore i hi x ∈
                                            openSegment ℝ α.vertices[i] x ∧
                                          cutAfter i hi x ∈
                                            openSegment ℝ x α.vertices[i + 1] ∧
                                            cutBefore i hi x ∈ W ∧
                                              cutAfter i hi x ∈ W ∧
                                                segment ℝ (cutBefore i hi x)
                                                    (cutAfter i hi x) ∩
                                                    γ.carrier =
                                                  {x}) ∧
                                  (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                                      (x y : EuclideanSpace ℝ (Fin 2)),
                                      x ∈ openSegment ℝ α.vertices[i]
                                          α.vertices[i + 1] →
                                        y ∈ openSegment ℝ α.vertices[i]
                                            α.vertices[i + 1] →
                                          x ∈ γ.carrier →
                                            y ∈ γ.carrier →
                                              x ≠ y →
                                                Disjoint
                                                  (segment ℝ (cutBefore i hi x)
                                                    (cutAfter i hi x))
                                                  (segment ℝ (cutBefore i hi y)
                                                    (cutAfter i hi y))) ∧
                                    (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                                        (y : EuclideanSpace ℝ (Fin 2)),
                                        y ∈ segment ℝ α.vertices[i]
                                            α.vertices[i + 1] →
                                          y ∈ γ.carrier →
                                            ∃ x : EuclideanSpace ℝ (Fin 2),
                                              x ∈ openSegment ℝ α.vertices[i]
                                                  α.vertices[i + 1] ∧
                                                x ∈ γ.carrier ∧
                                                  y ∈ segment ℝ (cutBefore i hi x)
                                                    (cutAfter i hi x)) := by
-- BODY
  intro hK hΓcarrier hγvertices hαK hαsource hαtarget hγsourceα hγtargetα
    hgp hattach hXnonempty
  obtain ⟨δ, hδcarrier, hδrelativeInterior, hδvertices, hδverticesAvoid,
      hXfiniteδ, hδsourceα, hδtargetα, hδK, hδtargetK⟩ :=
    ArcCrossingOrientedCrossingData K γ Γ α hΓcarrier hγvertices hγsourceα
      hγtargetα hgp hattach
  have hXnonemptyδ : (α.carrier ∩ δ.carrier).Nonempty := by
    rwa [hδcarrier]
  obtain ⟨ε, hεpos, hεle_dist, hδfarCompact, hδfarDisjointK⟩ :=
    ArcCrossingAttachmentClearance K δ α δ.source hδsourceα hXfiniteδ
      hXnonemptyδ hδK
  obtain ⟨j₀, hj₀, hfirstSegmentNonempty, hfirstSegment_min,
      hbeforeFirstSegment_disjoint⟩ :=
    ArcCrossingFirstSegmentIndex δ α hXnonemptyδ
  obtain ⟨c, hcseg, hc_ne_left, hc_ne_right, hc_notα, hprefix_subset⟩ :=
    ArcCrossingFirstSegmentPrefixPoint δ α j₀ hj₀ hXfiniteδ
      hfirstSegmentNonempty
      (hδverticesAvoid δ.vertices[j₀]
        (List.getElem_mem (l := δ.vertices) (n := j₀)
          (Nat.lt_of_succ_lt hj₀)))
      (hδverticesAvoid δ.vertices[j₀ + 1]
        (List.getElem_mem (l := δ.vertices) (n := j₀ + 1) hj₀))
  have hcOpenδ : c ∈ openSegment ℝ δ.vertices[j₀] δ.vertices[j₀ + 1] := by
    exact mem_openSegment_of_ne_left_right (𝕜 := ℝ)
      hc_ne_left.symm hc_ne_right.symm hcseg
  have hprefix_disjoint :
      Disjoint (segment ℝ δ.vertices[j₀] c) α.carrier := by
    rw [Set.disjoint_left]
    intro z hzprefix hzα
    exact (hprefix_subset hzprefix).2 hzα
  obtain ⟨τ, hτvertices, hτsource, hτtarget, hτcarrier_subset,
      hcrossings_tail, hτKdisjoint⟩ :=
    ArcCrossingOrderedTailArc K δ α j₀ c hj₀ hcOpenδ hc_notα
      hbeforeFirstSegment_disjoint hprefix_disjoint hδverticesAvoid hδK
  obtain ⟨r₀, r₁, d, η, hτEndpointIsolation, hdOpen, hdist_cd_lt,
      hnear_germ_ball, hnear_germ_negative, hfarPrefixCompact,
      hfarPrefixDisjointTail, hηpos, hηsep⟩ :=
    ArcCrossingTailSourcePrefixData K δ τ j₀ c hK hj₀ hcOpenδ hτvertices
      hτKdisjoint
  obtain ⟨ρT, rT, K₁, hρTpos, hrTpos, hrTlt, hK₁pos, hDstar_subset,
      hDstar_open, hDstar_connected, hτEndpointIsolationT,
      hterminalLeftCone_Dstar, hterminalRightCone_Dstar⟩ :=
    ArcCrossingTerminalSlitDiskData K δ τ j₀ c d r₀ r₁ η hj₀ hcOpenδ
      hτvertices hτtarget hτEndpointIsolation hηpos hηsep
  let hprevτ : τ.vertices.length - 2 < τ.vertices.length := by
    have hlen := τ.length_ge_two
    omega
  let base : EuclideanSpace ℝ (Fin 2) :=
    τ.vertices[τ.vertices.length - 2]'hprevτ - τ.target
  let ray : Set (EuclideanSpace ℝ (Fin 2)) :=
    {q | ∃ t : ℝ, 0 < t ∧ q = τ.target + t • base}
  let Dstar : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball τ.target ρT \
      (ray ∪ ({τ.target} : Set (EuclideanSpace ℝ (Fin 2))))
  have hDstar_subset' : Dstar ⊆ (K ∪ δ.carrier)ᶜ := by
    simpa [Dstar, ray, base, hprevτ] using hDstar_subset
  have hDstar_open' : IsOpen Dstar := by
    simpa [Dstar, ray, base, hprevτ] using hDstar_open
  have hDstar_connected' : IsConnected Dstar := by
    simpa [Dstar, ray, base, hprevτ] using hDstar_connected
  have hterminalLeftCone_Dstar' :
      PolygonalArcTerminalEndpointLeftCone τ rT K₁ ⊆ Dstar := by
    simpa [Dstar, ray, base, hprevτ] using hterminalLeftCone_Dstar
  have hterminalRightCone_Dstar' :
      PolygonalArcInitialEndpointLeftCone (PolygonalArcReverse τ) rT K₁ ⊆
        Dstar := by
    simpa [Dstar, ray, base, hprevτ] using hterminalRightCone_Dstar
  have hcarrier_cover :
      δ.carrier ⊆
        (ArcCrossingEarlierPrefix δ j₀ hj₀ ∪ segment ℝ δ.vertices[j₀] d) ∪
          segment ℝ d c ∪ τ.carrier := by
    sorry
  obtain ⟨S, W, hW_eq, hW_subset_delta, hW_open, hW_connected, hW_path,
      hDstar_left, hDstar_right, hleft_subset_W, hright_subset_W,
      hτ_relativeInterior_subset_collar, hS_collar_open,
      hS_collar_without_tail⟩ :=
    ArcCrossingCollarBridgeData K Dstar δ τ j₀ c d r₀ rT K₁ η hj₀
      hcOpenδ hτvertices hτsource hτEndpointIsolationT hK₁pos
      hnear_germ_ball hnear_germ_negative hηpos hηsep hcarrier_cover
      hDstar_subset' hDstar_open' hDstar_connected' hterminalLeftCone_Dstar'
      hterminalRightCone_Dstar'
  have hW_subset : W ⊆ (K ∪ γ.carrier)ᶜ := by
    simpa [hδcarrier] using hW_subset_delta
  sorry
