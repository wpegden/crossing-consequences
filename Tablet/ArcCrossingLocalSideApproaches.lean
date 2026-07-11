import Tablet.ArcCrossingSegmentOccurrenceParameters
import Tablet.ArcCrossingSegmentParameterGapPiece
import Tablet.ArcCrossingCutWindowParameters
import Tablet.PolygonalArc
import Tablet.PolygonalPathOriginalSegmentGap
import Tablet.PolygonalPathFiniteChainConcat
import Tablet.PolygonalPath
import Tablet.PolygonallyPathConnected

open Classical
noncomputable section

-- [TABLET NODE: ArcCrossingLocalSideApproaches]
lemma ArcCrossingLocalSideApproaches
    (K : Set (EuclideanSpace ℝ (Fin 2))) (γ : PolygonalArc) (α : PolygonalPath)
    (W : Set (EuclideanSpace ℝ (Fin 2)))
    (cutBefore cutAfter :
      ∀ (i : ℕ), i + 1 < α.vertices.length →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    Set.Finite (α.carrier ∩ γ.carrier) →
      α.carrier ⊆ Kᶜ →
        α.source ∈ (K ∪ γ.carrier)ᶜ →
          α.target ∈ (K ∪ γ.carrier)ᶜ →
            W ⊆ (K ∪ γ.carrier)ᶜ →
              PolygonallyPathConnected W →
                (∀ v : EuclideanSpace ℝ (Fin 2), v ∈ α.vertices → v ∉ γ.carrier) →
                (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                    (x : EuclideanSpace ℝ (Fin 2)),
                    x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                      x ∈ γ.carrier →
                        cutBefore i hi x ∈ openSegment ℝ α.vertices[i] x ∧
                          cutAfter i hi x ∈ openSegment ℝ x α.vertices[i + 1] ∧
                            cutBefore i hi x ∈ W ∧
                              cutAfter i hi x ∈ W ∧
                                segment ℝ (cutBefore i hi x) (cutAfter i hi x) ∩
                                    γ.carrier =
                                  {x}) →
                  (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                      (x y : EuclideanSpace ℝ (Fin 2)),
                      x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                        y ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                          x ∈ γ.carrier →
                            y ∈ γ.carrier →
                              x ≠ y →
                                Disjoint
                                  (segment ℝ (cutBefore i hi x) (cutAfter i hi x))
                                  (segment ℝ (cutBefore i hi y) (cutAfter i hi y))) →
                    (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                        (y : EuclideanSpace ℝ (Fin 2)),
                        y ∈ segment ℝ α.vertices[i] α.vertices[i + 1] →
                          y ∈ γ.carrier →
                            ∃ x : EuclideanSpace ℝ (Fin 2),
                              x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] ∧
                                x ∈ γ.carrier ∧
                                  y ∈ segment ℝ (cutBefore i hi x) (cutAfter i hi x)) →
                      ∃ α' : PolygonalPath,
                        α'.source = α.source ∧
                          α'.target = α.target ∧
                            α'.carrier ⊆ (K ∪ γ.carrier)ᶜ := by
-- BODY
  intro hfinite hαK hαsource hαtarget hWsub hWpath hαverticesAvoidγ hcut hordered hcover
  let Safe : Set (EuclideanSpace ℝ (Fin 2)) := (K ∪ γ.carrier)ᶜ
  by_cases hXempty :
      α.carrier ∩ γ.carrier = (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  · refine ⟨α, rfl, rfl, ?_⟩
    intro z hzα hzSafe
    rcases hzSafe with hzK | hzγ
    · exact hαK hzα hzK
    · have hzX : z ∈ α.carrier ∩ γ.carrier := ⟨hzα, hzγ⟩
      rw [hXempty] at hzX
      exact hzX
  · suffices hpieces :
        ∃ (pieces : List PolygonalPath) (first last : PolygonalPath),
          pieces.head? = some first ∧
            pieces.getLast? = some last ∧
              first.source = α.source ∧
                last.target = α.target ∧
                  (∀ η : PolygonalPath, η ∈ pieces → η.carrier ⊆ Safe) ∧
                    (∀ (i : ℕ) (hi : i + 1 < pieces.length),
                      (pieces[i]).target = (pieces[i + 1]).source) by
      rcases hpieces with
        ⟨pieces, first, last, hhead, hlast, hfirst, hlast_target,
          hpieces_safe, hpieces_chain⟩
      rcases
          PolygonalPathFiniteChainConcat Safe pieces first last hhead hlast
            hpieces_safe hpieces_chain with
        ⟨α', hα'source, hα'target, hα'safe⟩
      refine ⟨α', ?_, ?_, ?_⟩
      · rw [hα'source, hfirst]
      · rw [hα'target, hlast_target]
      · simpa [Safe] using hα'safe
    -- The remaining finite-surgery work is to construct this ordered list of
    -- safe gap pieces and W-detour pieces from the occurrence windows.
    have originalGapPiece :
        ∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
            (p q : EuclideanSpace ℝ (Fin 2)),
          segment ℝ p q ⊆ segment ℝ α.vertices[i] α.vertices[i + 1] →
            Disjoint (segment ℝ p q) γ.carrier →
              ∃ η : PolygonalPath,
                η.source = p ∧ η.target = q ∧ η.carrier ⊆ Safe := by
      intro i hi p q hpq_subset hpq_disjoint
      simpa [Safe] using
        PolygonalPathOriginalSegmentGap K γ.carrier α i hi p q hαK
          hpq_subset hpq_disjoint
    have detourPiece :
        ∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
            (x : EuclideanSpace ℝ (Fin 2)),
          x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
            x ∈ γ.carrier →
              ∃ η : PolygonalPath,
                η.source = cutBefore i hi x ∧
                  η.target = cutAfter i hi x ∧
                    η.carrier ⊆ Safe := by
      intro i hi x hxOpen hxγ
      rcases hcut i hi x hxOpen hxγ with
        ⟨_hbefore, _hafter, hbeforeW, hafterW, _hsegment⟩
      rcases hWpath hbeforeW hafterW with
        ⟨η, hηsource, hηtarget, hηcarrier⟩
      refine ⟨η, hηsource, hηtarget, ?_⟩
      intro z hz
      exact hWsub (hηcarrier hz)
    have segmentOccurrenceParameters :
        ∀ (i : ℕ) (hi : i + 1 < α.vertices.length),
          ∃ params : List ℝ,
            params.Nodup ∧
              params.SortedLT ∧
                (∀ t : ℝ, t ∈ params ↔
                  AffineMap.lineMap α.vertices[i] α.vertices[i + 1] t ∈
                    openSegment ℝ α.vertices[i] α.vertices[i + 1] ∩ γ.carrier) ∧
                  (∀ t : ℝ, t ∈ params → 0 < t ∧ t < 1) ∧
                    (∀ x : EuclideanSpace ℝ (Fin 2),
                      x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                        x ∈ γ.carrier →
                          ∃ t : ℝ,
                            t ∈ params ∧ 0 < t ∧ t < 1 ∧
                              AffineMap.lineMap α.vertices[i] α.vertices[i + 1] t = x) ∧
                      (∀ n (hn : n + 1 < params.length), params[n] < params[n + 1]) ∧
                        (∀ n (hn : n + 1 < params.length) t,
                          0 < t → t < 1 →
                            AffineMap.lineMap α.vertices[i] α.vertices[i + 1] t ∈
                              γ.carrier →
                              ¬ (params[n] < t ∧ t < params[n + 1])) := by
      intro i hi
      exact ArcCrossingSegmentOccurrenceParameters γ α i hi hfinite hαverticesAvoidγ
    have parameterGapPiece :
        ∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
            (left right s t : ℝ),
          left < s →
            s ≤ t →
              t < right →
                0 < left →
                  right < 1 →
                    (∀ u : ℝ, 0 < u → u < 1 →
                      (AffineMap.lineMap α.vertices[i] α.vertices[i + 1]) u ∈ γ.carrier →
                        ¬ (left < u ∧ u < right)) →
                      ∃ η : PolygonalPath,
                        η.source =
                            (AffineMap.lineMap α.vertices[i] α.vertices[i + 1]) s ∧
                          η.target =
                            (AffineMap.lineMap α.vertices[i] α.vertices[i + 1]) t ∧
                            η.carrier ⊆ Safe := by
      intro i hi left right s t hleft_s hst ht_right hleft_pos hright_lt_one hno
      simpa [Safe] using
        ArcCrossingSegmentParameterGapPiece K γ α i hi left right s t hαK
          hleft_s hst ht_right hleft_pos hright_lt_one hno
    have cutWindowParameters :
        ∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
            (x : EuclideanSpace ℝ (Fin 2)) (p : ℝ),
          0 < p →
            p < 1 →
              AffineMap.lineMap α.vertices[i] α.vertices[i + 1] p = x →
                x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                  x ∈ γ.carrier →
                    ∃ b a : ℝ,
                      0 < b ∧ b < p ∧ p < a ∧ a < 1 ∧
                        AffineMap.lineMap α.vertices[i] α.vertices[i + 1] b =
                          cutBefore i hi x ∧
                          AffineMap.lineMap α.vertices[i] α.vertices[i + 1] a =
                            cutAfter i hi x := by
      intro i hi x p hp0 hp1 hp_eq hxOpen hxγ
      rcases hcut i hi x hxOpen hxγ with
        ⟨hbefore, hafter, _hbeforeW, _hafterW, _hsegment⟩
      exact
        ArcCrossingCutWindowParameters α i hi x (cutBefore i hi x) (cutAfter i hi x) p
          hp0 hp1 hp_eq hbefore hafter
    sorry
