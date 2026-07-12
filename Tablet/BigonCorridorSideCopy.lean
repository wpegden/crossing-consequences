import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc
import Tablet.BigonCorridorChargeCardBound
import Tablet.PolygonalArcEndpointGluedSegmentCertificates
import Tablet.PolygonalArcFromEndpointGluedPieces

open Classical
noncomputable section

-- [TABLET NODE: BigonCorridorSideCopy]
lemma BigonCorridorSideCopy
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA Xnew : Finset (EuclideanSpace ℝ (Fin 2)))
    (n : ℕ) (Piece : ℕ → PolygonalArc)
    (charge : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    K.carrier = H →
      Set.Finite Bad →
        (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
      Aarc.source = Barc.source →
        Aarc.target = Barc.target →
          BplusArc.source = Aarc.target →
            Aarc.source ≠ Aarc.target →
              Aarc.target ≠ BplusArc.target →
                Aarc.source ≠ BplusArc.target →
                  Aarc.carrier ∩ Barc.carrier =
                      ({Aarc.source, Aarc.target} :
                        Set (EuclideanSpace ℝ (Fin 2))) →
                    Aarc.carrier ∩ BplusArc.carrier =
                        ({Aarc.target} : Set (EuclideanSpace ℝ (Fin 2))) →
                      Barc.carrier ∩ BplusArc.carrier =
                          ({Aarc.target} : Set (EuclideanSpace ℝ (Fin 2))) →
                        BplusArc.carrier ∩ H =
                            ({Aarc.target, BplusArc.target} :
                              Set (EuclideanSpace ℝ (Fin 2))) →
                          Rbeta ⊆ H →
                            BplusArc.target ∈ Rbeta →
                              Rbeta ∩ (Barc.carrier ∪ BplusArc.carrier) =
                                  ({BplusArc.target} :
                                    Set (EuclideanSpace ℝ (Fin 2))) →
                                BplusArc.target ∉ Aarc.carrier →
                                  (∀ p : EuclideanSpace ℝ (Fin 2),
                                    p ∈ XA ↔
                                      p ∈ Aarc.carrier \
                                          ({Aarc.source, Aarc.target} :
                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                        p ∈ H) →
                                    (∀ p q : EuclideanSpace ℝ (Fin 2),
                                      p ≠ q →
                                        segment ℝ p q ⊆ Aarc.carrier ∩ H →
                                          False) →
                                      (Piece 0).source = Aarc.source →
                                        (Piece n).target = BplusArc.target →
                                          (∀ i : ℕ, i < n →
                                            (Piece i).target =
                                              (Piece (i + 1)).source) →
                                            (∀ i : ℕ, i < n →
                                              (Piece i).carrier ∩
                                                  (Piece (i + 1)).carrier =
                                                ({(Piece i).target} :
                                                  Set (EuclideanSpace ℝ (Fin 2)))) →
                                              (∀ i j : ℕ, i ≤ n → j ≤ n →
                                                i + 1 < j →
                                                  Disjoint (Piece i).carrier
                                                    (Piece j).carrier) →
                                                (∀ i : ℕ, i < n →
                                                  (Piece i).target ∉
                                                    (Aarc.carrier ∪
                                                      Barc.carrier ∪
                                                        BplusArc.carrier ∪
                                                          Rbeta ∪ H ∪ Bad)) →
                                                (∀ i : ℕ, i ≤ n →
                                                  (Piece i).relativeInterior ∩
                                                      (Aarc.carrier ∪
                                                        Barc.carrier ∪
                                                          BplusArc.carrier ∪
                                                            Rbeta ∪ Bad) =
                                                    (∅ :
                                                      Set (EuclideanSpace ℝ
                                                        (Fin 2)))) →
                                                  (∀ z :
                                                    EuclideanSpace ℝ (Fin 2),
                                                    z ∈ Xnew ↔
                                                      (∃ i : ℕ,
                                                        i ≤ n ∧
                                                          z ∈
                                                            (Piece i).relativeInterior) ∧
                                                        z ∈ H) →
                                                    (∀ z :
                                                      EuclideanSpace ℝ (Fin 2),
                                                      z ∈ Xnew →
                                                        charge z ∈ XA ∧
                                                          charge z ∉ Rbeta) →
                                                      (∀ z w :
                                                        EuclideanSpace ℝ (Fin 2),
                                                        z ∈ Xnew → w ∈ Xnew →
                                                          charge z = charge w →
                                                            z = w) →
                                                        (∀ z :
                                                          EuclideanSpace ℝ
                                                            (Fin 2),
                                                          z ∈ Xnew →
                                                            z ∉ Bad ∧
                                                              z ∉
                                                                (K.points :
                                                                  Set
                                                                    (EuclideanSpace ℝ
                                                                      (Fin 2))) ∧
                                                                ∃ i : ℕ,
                                                                  i ≤ n ∧
                                                                    ∃ j : ℕ,
                                                                      ∃ hj :
                                                                        j + 1 <
                                                                          (Piece i).vertices.length,
                                                                        z ∈
                                                                            openSegment ℝ
                                                                              (Piece i).vertices[j]
                                                                              (Piece i).vertices[j + 1] ∧
                                                                          ∃! s :
                                                                            EuclideanSpace ℝ
                                                                                (Fin 2) ×
                                                                              EuclideanSpace ℝ
                                                                                (Fin 2),
                                                                            s ∈ K.segments ∧
                                                                              z ∈
                                                                                openSegment ℝ
                                                                                  s.1 s.2 ∧
                                                                                ¬ ∃ c : ℝ,
                                                                                  s.2 - s.1 =
                                                                                    c •
                                                                                      ((Piece i).vertices[j + 1] -
                                                                                        (Piece i).vertices[j])) →
                                                          (∀ p :
                                                            EuclideanSpace ℝ
                                                              (Fin 2),
                                                            p ∈ XA →
                                                              p ∈ Rbeta →
                                                                ∃ i : ℕ,
                                                                  i ≤ n ∧
                                                                    (Piece i).relativeInterior ∩
                                                                        H =
                                                                      (∅ :
                                                                        Set
                                                                          (EuclideanSpace ℝ
                                                                            (Fin 2))) ∧
                                                                      (Piece i).relativeInterior ∩
                                                                          Rbeta =
                                                                        (∅ :
                                                                          Set
                                                                            (EuclideanSpace ℝ
                                                                              (Fin 2)))) →
                                                            ∃ B' : PolygonalArc,
                                                              B'.source =
                                                                  Aarc.source ∧
                                                                B'.target =
                                                                  BplusArc.target ∧
                                                                  B'.carrier ∩
                                                                      Aarc.carrier =
                                                                    ({Aarc.source} :
                                                                      Set
                                                                        (EuclideanSpace ℝ
                                                                          (Fin 2))) ∧
                                                                    B'.carrier ∩
                                                                        (Barc.carrier ∪
                                                                          BplusArc.carrier) =
                                                                      ({Aarc.source,
                                                                          BplusArc.target} :
                                                                        Set
                                                                          (EuclideanSpace ℝ
                                                                            (Fin 2))) ∧
                                                                      B'.carrier ∩
                                                                          Rbeta =
                                                                        ({BplusArc.target} :
                                                                          Set
                                                                            (EuclideanSpace ℝ
                                                                              (Fin 2))) ∧
                                                                        Disjoint B'.relativeInterior
                                                                          Bad ∧
                                                                          (∀ z :
                                                                            EuclideanSpace ℝ
                                                                              (Fin 2),
                                                                            z ∈ Xnew ↔
                                                                              z ∈
                                                                                  B'.relativeInterior ∧
                                                                                z ∈ H) ∧
                                                                            Xnew.card ≤
                                                                              XA.card ∧
                                                                              (∀ z :
                                                                                EuclideanSpace ℝ
                                                                                  (Fin 2),
                                                                                z ∈ Xnew →
                                                                                  z ∉ Bad ∧
                                                                                    z ∉
                                                                                      (K.points :
                                                                                        Set
                                                                                          (EuclideanSpace ℝ
                                                                                            (Fin 2))) ∧
                                                                                      ∃ j : ℕ,
                                                                                        ∃ hj :
                                                                                          j + 1 <
                                                                                            B'.vertices.length,
                                                                                          z ∈
                                                                                              openSegment ℝ
                                                                                                B'.vertices[j]
                                                                                                B'.vertices[j + 1] ∧
                                                                                            ∃! s :
                                                                                              EuclideanSpace ℝ
                                                                                                  (Fin 2) ×
                                                                                                EuclideanSpace ℝ
                                                                                                  (Fin 2),
                                                                                              s ∈ K.segments ∧
                                                                                                z ∈
                                                                                                  openSegment ℝ
                                                                                                    s.1 s.2 ∧
                                                                                                  ¬ ∃ c : ℝ,
                                                                                                    s.2 - s.1 =
                                                                                                      c •
                                                                                                        (B'.vertices[j + 1] -
                                                                                                          B'.vertices[j])) := by
-- BODY
  intro hK hBad hKpts hAsrc hAtgt hBpsrc hAne hAtgt_ne hAsrc_ne
    hAB hABp hBBp hBplusH hRsub hytail hRtail hyA hXA hAno
    hP0 hPn hsucc hadj hdisj hjoin hpieceAvoid hXnew hcharge hinj
    hXnewClean hsameBeta
  have hcard : Xnew.card ≤ XA.card :=
    BigonCorridorChargeCardBound XA Xnew charge
      (by
        intro z hz
        exact (hcharge z hz).1)
      (by
        intro z w hz hw hzw
        exact hinj z w hz hw hzw)
  have arc_source_mem_carrier :
      ∀ Γ : PolygonalArc, Γ.source ∈ Γ.carrier := by
    intro Γ
    rw [Γ.carrier_eq]
    refine ⟨0, ?_, ?_⟩
    · have hlen := Γ.length_ge_two
      omega
    · have h0 : 0 < Γ.vertices.length := by
        have hlen := Γ.length_ge_two
        omega
      have h1 : 0 + 1 < Γ.vertices.length := by
        have hlen := Γ.length_ge_two
        omega
      have hsource : Γ.vertices[0] = Γ.source := by
        have hhead := Γ.source_eq_head
        rw [List.head?_eq_getElem?] at hhead
        rw [List.getElem?_eq_getElem h0] at hhead
        exact Option.some.inj hhead
      simpa [hsource] using
        left_mem_segment ℝ (Γ.vertices[0]'h0) (Γ.vertices[0 + 1]'h1)
  have arc_target_mem_carrier :
      ∀ Γ : PolygonalArc, Γ.target ∈ Γ.carrier := by
    intro Γ
    rw [Γ.carrier_eq]
    refine ⟨Γ.vertices.length - 2, ?_, ?_⟩
    · have hlen := Γ.length_ge_two
      omega
    · have hlast_lt : Γ.vertices.length - 1 < Γ.vertices.length := by
        have hlen := Γ.length_ge_two
        omega
      have htarget : Γ.vertices[Γ.vertices.length - 1] = Γ.target := by
        have hlast := Γ.target_eq_last
        rw [List.getLast?_eq_getElem?] at hlast
        rw [List.getElem?_eq_getElem hlast_lt] at hlast
        exact Option.some.inj hlast
      have hidx : Γ.vertices.length - 2 + 1 = Γ.vertices.length - 1 := by
        have hlen := Γ.length_ge_two
        omega
      simpa [hidx, htarget] using
        right_mem_segment ℝ Γ.vertices[Γ.vertices.length - 2]
          Γ.vertices[Γ.vertices.length - 2 + 1]
  let pieces : List PolygonalArc :=
    List.ofFn (fun i : Fin (n + 1) => Piece i.1)
  have hpieces_len : pieces.length = n + 1 := by
    simp [pieces]
  have hpieces_get :
      ∀ {i : ℕ} (hi : i < pieces.length), pieces[i] = Piece i := by
    intro i hi
    have hi' : i < n + 1 := by
      simpa [hpieces_len] using hi
    have h :=
      List.get_ofFn (fun k : Fin (n + 1) => Piece k.1)
        ⟨i, by simpa using hi'⟩
    simpa [pieces] using h
  have hpieces_mem_index :
      ∀ {Γ : PolygonalArc}, Γ ∈ pieces →
        ∃ i : ℕ, i ≤ n ∧ Γ = Piece i := by
    intro Γ hΓ
    dsimp [pieces] at hΓ
    rw [List.mem_ofFn] at hΓ
    rcases hΓ with ⟨i, rfl⟩
    exact ⟨i.1, by omega, rfl⟩
  have hPiece_mem_of_le :
      ∀ {i : ℕ}, i ≤ n → Piece i ∈ pieces := by
    intro i hi
    dsimp [pieces]
    rw [List.mem_ofFn]
    exact ⟨⟨i, by omega⟩, rfl⟩
  have hsucc_list :
      ∀ i (hi : i + 1 < pieces.length),
        (pieces[i]).target = (pieces[i + 1]).source := by
    intro i hi
    have hi_n : i < n := by
      rw [hpieces_len] at hi
      omega
    have hget_i : pieces[i] = Piece i :=
      hpieces_get (by omega)
    have hget_succ : pieces[i + 1] = Piece (i + 1) :=
      hpieces_get (by omega)
    rw [hget_i, hget_succ]
    exact hsucc i hi_n
  have hsegmentCerts :=
    PolygonalArcEndpointGluedSegmentCertificates
      (pieces := pieces)
      (successive_attach := hsucc_list)
      (successive_carrier_intersections_subset := by
        intro i hi p hp
        have hi_n : i < n := by
          rw [hpieces_len] at hi
          omega
        have hget_i : pieces[i] = Piece i :=
          hpieces_get (by omega)
        have hget_succ : pieces[i + 1] = Piece (i + 1) :=
          hpieces_get (by omega)
        have hp_piece :
            p ∈ (Piece i).carrier ∩ (Piece (i + 1)).carrier := by
          simpa [hget_i, hget_succ] using hp
        have hp_single :
            p ∈ ({(Piece i).target} :
              Set (EuclideanSpace ℝ (Fin 2))) := by
          have hEq := hadj i hi_n
          simpa [hEq] using hp_piece
        simpa [hget_i] using hp_single)
      (non_successive_carrier_disjoint := by
        intro i j hi hj hij
        have hi_le : i ≤ n := by
          rw [hpieces_len] at hi
          omega
        have hj_le : j ≤ n := by
          rw [hpieces_len] at hj
          omega
        rcases hij with hij | hji
        · have hget_i : pieces[i] = Piece i := hpieces_get hi
          have hget_j : pieces[j] = Piece j := hpieces_get hj
          simpa [hget_i, hget_j] using hdisj i j hi_le hj_le hij
        · have hget_i : pieces[i] = Piece i := hpieces_get hi
          have hget_j : pieces[j] = Piece j := hpieces_get hj
          simpa [hget_i, hget_j] using
            (hdisj j i hj_le hi_le hji).symm)
  have htransfer :=
    PolygonalArcEndpointGluedSegmentTransfer pieces hsucc_list
  have hglued_segment_endpoints_distinct :
      ∀ i
        (hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length),
        (PolygonalArcEndpointGluedVertices pieces)[i] ≠
          (PolygonalArcEndpointGluedVertices pieces)[i + 1] := by
    intro i hi
    rcases htransfer.2 i hi with
      ⟨piece, _hpiece, m, hm, hmatch | hmatch⟩
    · have hpiece_ne : piece.vertices[m] ≠ piece.vertices[m + 1] := by
        intro heq
        have hm_left : m < piece.vertices.length := by omega
        have hm_right : m + 1 < piece.vertices.length := by omega
        have hidx : m = m + 1 :=
          (piece.simple_vertices.getElem_inj_iff
            (i := m) (j := m + 1)
            (hi := hm_left) (hj := hm_right)).1 heq
        omega
      intro hglued
      exact hpiece_ne (by
        calc
          piece.vertices[m] =
              (PolygonalArcEndpointGluedVertices pieces)[i] := hmatch.1.symm
          _ =
              (PolygonalArcEndpointGluedVertices pieces)[i + 1] := hglued
          _ = piece.vertices[m + 1] := hmatch.2)
    · have hpiece_ne : piece.vertices[m] ≠ piece.vertices[m + 1] := by
        intro heq
        have hm_left : m < piece.vertices.length := by omega
        have hm_right : m + 1 < piece.vertices.length := by omega
        have hidx : m = m + 1 :=
          (piece.simple_vertices.getElem_inj_iff
            (i := m) (j := m + 1)
            (hi := hm_left) (hj := hm_right)).1 heq
        omega
      intro hglued
      exact hpiece_ne (by
        calc
          piece.vertices[m] =
              (PolygonalArcEndpointGluedVertices pieces)[i + 1] := hmatch.2.symm
          _ =
              (PolygonalArcEndpointGluedVertices pieces)[i] := hglued.symm
          _ = piece.vertices[m + 1] := hmatch.1)
  have hpiece_relativeInterior_avoids_endpoints :
      ∀ Γ, Γ ∈ pieces →
        Disjoint Γ.relativeInterior
          ({Aarc.source, BplusArc.target} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
    intro Γ hΓ
    rcases hpieces_mem_index hΓ with ⟨i, hi_le, rfl⟩
    rw [Set.disjoint_left]
    intro p hp hpEndpoint
    have hp_old :
        p ∈ Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ Bad := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpEndpoint
      rcases hpEndpoint with hp_source | hp_target
      · subst p
        simp [arc_source_mem_carrier Aarc]
      · subst p
        simp [arc_target_mem_carrier BplusArc]
    have hp_forbidden :
        p ∈ (Piece i).relativeInterior ∩
          (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ Bad) :=
      ⟨hp, hp_old⟩
    have havoid := hpieceAvoid i hi_le
    rw [havoid] at hp_forbidden
    exact hp_forbidden
  rcases PolygonalArcFromEndpointGluedPieces
      (pieces := pieces)
      (source := Aarc.source)
      (target := BplusArc.target)
      (hpieces := by simp [pieces])
      (first_source := by
        intro Γ hhead
        have hΓ : Γ = Piece 0 := by
          dsimp [pieces] at hhead
          simpa using hhead.symm
        simpa [hΓ] using hP0)
      (last_target := by
        intro Γ hlast
        have hne : pieces ≠ [] := by
          simp [pieces]
        have hval : pieces.getLast hne = Γ := by
          rw [List.getLast?_eq_getLast_of_ne_nil hne] at hlast
          exact Option.some.inj hlast
        have hlast_piece : pieces.getLast hne = Piece n := by
          dsimp [pieces]
          simpa using
            (List.getLast_ofFn_succ
              (fun i : Fin (n + 1) => Piece i.1))
        have hΓ : Γ = Piece n := hval.symm.trans hlast_piece
        simpa [hΓ] using hPn)
      (successive_attach := hsucc_list)
      (glued_segment_endpoints_distinct := hglued_segment_endpoints_distinct)
      (adjacent_segment_intersections := by
        intro i hi
        exact hsegmentCerts.1 i hi)
      (nonadjacent_segment_disjoint := by
        intro i j hi hj hij
        exact hsegmentCerts.2 hi hj hij)
      (piece_relativeInterior_avoids_endpoints :=
        hpiece_relativeInterior_avoids_endpoints) with
    ⟨B', hB'vertices, hB'source, hB'target, hB'carrier,
      hB'relativeInterior, hpiece_subset_B', hpiece_lift_B',
      hsegment_localized_B'⟩
  refine ⟨B', hB'source, hB'target, ?_⟩
  have hB'_source_mem : Aarc.source ∈ B'.carrier := by
    simpa [hB'source] using arc_source_mem_carrier B'
  have hB'_target_mem : BplusArc.target ∈ B'.carrier := by
    simpa [hB'target] using arc_target_mem_carrier B'
  have hsource_in_Barc_union :
      Aarc.source ∈ Barc.carrier ∪ BplusArc.carrier := by
    left
    simpa [hAsrc] using arc_source_mem_carrier Barc
  have hsource_not_Rbeta : Aarc.source ∉ Rbeta := by
    intro hsrcR
    have hmem :
        Aarc.source ∈ Rbeta ∩ (Barc.carrier ∪ BplusArc.carrier) :=
      ⟨hsrcR, hsource_in_Barc_union⟩
    have hsing :
        Aarc.source ∈ ({BplusArc.target} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [hRtail] using hmem
    have heq : Aarc.source = BplusArc.target := by
      simpa using hsing
    exact hAsrc_ne heq
  have hpiece_carrier_cases :
      ∀ i (hi : i ≤ n) p,
        p ∈ (Piece i).carrier →
          p = (Piece i).source ∨
            p = (Piece i).target ∨ p ∈ (Piece i).relativeInterior := by
    intro i hi p hp
    by_cases hsrcp : p = (Piece i).source
    · exact Or.inl hsrcp
    · by_cases htgtp : p = (Piece i).target
      · exact Or.inr (Or.inl htgtp)
      · right
        right
        rw [(Piece i).relativeInterior_eq]
        exact ⟨hp, by simp [hsrcp, htgtp]⟩
  have hpiece_source_cases :
      ∀ i (hi : i ≤ n),
        (Piece i).source = Aarc.source ∨
          (Piece i).source ∉
            (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
              Rbeta ∪ H ∪ Bad) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst i
      exact Or.inl hP0
    · right
      have hpred_lt : i - 1 < n := by omega
      have hsrc : (Piece i).source = (Piece (i - 1)).target := by
        have h := hsucc (i - 1) hpred_lt
        have hidx : i - 1 + 1 = i := by omega
        simpa [hidx] using h.symm
      have hnot := hjoin (i - 1) hpred_lt
      simpa [hsrc] using hnot
  have hpiece_target_cases :
      ∀ i (hi : i ≤ n),
        (Piece i).target = BplusArc.target ∨
          (Piece i).target ∉
            (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
              Rbeta ∪ H ∪ Bad) := by
    intro i hi
    by_cases hin : i = n
    · subst i
      exact Or.inl hPn
    · right
      exact hjoin i (by omega)
  have hB'carrier_piece :
      ∀ {p : EuclideanSpace ℝ (Fin 2)}, p ∈ B'.carrier →
        ∃ i : ℕ, i ≤ n ∧ p ∈ (Piece i).carrier := by
    intro p hp
    have hpPieces :
        p ∈ {q | ∃ piece : PolygonalArc, piece ∈ pieces ∧
          q ∈ piece.carrier} := by
      simpa [hB'carrier] using hp
    rcases hpPieces with ⟨Γ, hΓ, hpΓ⟩
    rcases hpieces_mem_index hΓ with ⟨i, hi, rfl⟩
    exact ⟨i, hi, hpΓ⟩
  have hpiece_Aarc_inter :
      ∀ i (hi : i ≤ n) p,
        p ∈ (Piece i).carrier → p ∈ Aarc.carrier → p = Aarc.source := by
    intro i hi p hpPiece hpA
    rcases hpiece_carrier_cases i hi p hpPiece with hsrcp | htgtp | hrel
    · subst p
      rcases hpiece_source_cases i hi with hfirst | hnot
      · exact hfirst
      · exact False.elim (hnot (by simp [hpA]))
    · subst p
      rcases hpiece_target_cases i hi with hlast | hnot
      · exact False.elim (hyA (by simpa [hlast] using hpA))
      · exact False.elim (hnot (by simp [hpA]))
    · have hp_forbidden :
          p ∈ (Piece i).relativeInterior ∩
            (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
              Rbeta ∪ Bad) :=
        ⟨hrel, by simp [hpA]⟩
      have havoid := hpieceAvoid i hi
      rw [havoid] at hp_forbidden
      exact False.elim hp_forbidden
  have hpiece_Barc_Bplus_inter :
      ∀ i (hi : i ≤ n) p,
        p ∈ (Piece i).carrier →
          p ∈ Barc.carrier ∪ BplusArc.carrier →
            p = Aarc.source ∨ p = BplusArc.target := by
    intro i hi p hpPiece hpOld
    rcases hpiece_carrier_cases i hi p hpPiece with hsrcp | htgtp | hrel
    · subst p
      rcases hpiece_source_cases i hi with hfirst | hnot
      · exact Or.inl hfirst
      · have hpFull :
            (Piece i).source ∈
              (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
                Rbeta ∪ H ∪ Bad) := by
          rcases hpOld with hpBarc | hpBplus
          · simp [hpBarc]
          · simp [hpBplus]
        exact False.elim (hnot hpFull)
    · subst p
      rcases hpiece_target_cases i hi with hlast | hnot
      · exact Or.inr hlast
      · have hpFull :
            (Piece i).target ∈
              (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
                Rbeta ∪ H ∪ Bad) := by
          rcases hpOld with hpBarc | hpBplus
          · simp [hpBarc]
          · simp [hpBplus]
        exact False.elim (hnot hpFull)
    · have hp_forbidden :
          p ∈ (Piece i).relativeInterior ∩
            (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
              Rbeta ∪ Bad) :=
        ⟨hrel, by
          rcases hpOld with hpBarc | hpBplus
          · simp [hpBarc]
          · simp [hpBplus]⟩
      have havoid := hpieceAvoid i hi
      rw [havoid] at hp_forbidden
      exact False.elim hp_forbidden
  have hpiece_Rbeta_inter :
      ∀ i (hi : i ≤ n) p,
        p ∈ (Piece i).carrier → p ∈ Rbeta → p = BplusArc.target := by
    intro i hi p hpPiece hpR
    rcases hpiece_carrier_cases i hi p hpPiece with hsrcp | htgtp | hrel
    · subst p
      rcases hpiece_source_cases i hi with hfirst | hnot
      · exact False.elim (hsource_not_Rbeta (by simpa [hfirst] using hpR))
      · exact False.elim (hnot (by simp [hpR]))
    · subst p
      rcases hpiece_target_cases i hi with hlast | hnot
      · exact hlast
      · exact False.elim (hnot (by simp [hpR]))
    · have hp_forbidden :
          p ∈ (Piece i).relativeInterior ∩
            (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
              Rbeta ∪ Bad) :=
        ⟨hrel, by simp [hpR]⟩
      have havoid := hpieceAvoid i hi
      rw [havoid] at hp_forbidden
      exact False.elim hp_forbidden
  have hB'rel_bad :
      ∀ {p : EuclideanSpace ℝ (Fin 2)},
        p ∈ B'.relativeInterior → p ∈ Bad → False := by
    intro p hpRel hpBad
    have hpRelPieces :
        p ∈ {q | ∃ piece : PolygonalArc, piece ∈ pieces ∧
          q ∈ piece.carrier} \
          ({Aarc.source, BplusArc.target} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [hB'relativeInterior] using hpRel
    rcases hpRelPieces.1 with ⟨Γ, hΓ, hpΓ⟩
    have hpNotEndpoints :
        p ∉ ({Aarc.source, BplusArc.target} :
          Set (EuclideanSpace ℝ (Fin 2))) := hpRelPieces.2
    rcases hpieces_mem_index hΓ with ⟨i, hi, rfl⟩
    rcases hpiece_carrier_cases i hi p hpΓ with hsrcp | htgtp | hrel
    · subst p
      rcases hpiece_source_cases i hi with hfirst | hnot
      · exact hpNotEndpoints (by simp [hfirst])
      · exact hnot (by simp [hpBad])
    · subst p
      rcases hpiece_target_cases i hi with hlast | hnot
      · exact hpNotEndpoints (by simp [hlast])
      · exact hnot (by simp [hpBad])
    · have hp_forbidden :
          p ∈ (Piece i).relativeInterior ∩
            (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
              Rbeta ∪ Bad) :=
        ⟨hrel, by simp [hpBad]⟩
      have havoid := hpieceAvoid i hi
      rw [havoid] at hp_forbidden
      exact hp_forbidden
  have hB'rel_H_pieceRel :
      ∀ {p : EuclideanSpace ℝ (Fin 2)},
        p ∈ B'.relativeInterior → p ∈ H →
          ∃ i : ℕ, i ≤ n ∧ p ∈ (Piece i).relativeInterior := by
    intro p hpRel hpH
    have hpRelPieces :
        p ∈ {q | ∃ piece : PolygonalArc, piece ∈ pieces ∧
          q ∈ piece.carrier} \
          ({Aarc.source, BplusArc.target} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa [hB'relativeInterior] using hpRel
    rcases hpRelPieces.1 with ⟨Γ, hΓ, hpΓ⟩
    have hpNotEndpoints :
        p ∉ ({Aarc.source, BplusArc.target} :
          Set (EuclideanSpace ℝ (Fin 2))) := hpRelPieces.2
    rcases hpieces_mem_index hΓ with ⟨i, hi, rfl⟩
    rcases hpiece_carrier_cases i hi p hpΓ with hsrcp | htgtp | hrel
    · subst p
      rcases hpiece_source_cases i hi with hfirst | hnot
      · exact False.elim (hpNotEndpoints (by simp [hfirst]))
      · exact False.elim (hnot (by simp [hpH]))
    · subst p
      rcases hpiece_target_cases i hi with hlast | hnot
      · exact False.elim (hpNotEndpoints (by simp [hlast]))
      · exact False.elim (hnot (by simp [hpH]))
    · exact ⟨i, hi, hrel⟩
  have hB'A :
      B'.carrier ∩ Aarc.carrier =
        ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases hB'carrier_piece hp.1 with ⟨i, hi, hpPiece⟩
      have hp_eq := hpiece_Aarc_inter i hi p hpPiece hp.2
      simpa [hp_eq]
    · intro p hp
      have hp_eq : p = Aarc.source := by simpa using hp
      subst p
      exact ⟨hB'_source_mem, arc_source_mem_carrier Aarc⟩
  have hB'old :
      B'.carrier ∩ (Barc.carrier ∪ BplusArc.carrier) =
        ({Aarc.source, BplusArc.target} :
          Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases hB'carrier_piece hp.1 with ⟨i, hi, hpPiece⟩
      rcases hpiece_Barc_Bplus_inter i hi p hpPiece hp.2 with hp_eq | hp_eq
      · simpa [hp_eq]
      · simpa [hp_eq]
    · intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with hp_eq | hp_eq
      · subst p
        exact ⟨hB'_source_mem, hsource_in_Barc_union⟩
      · subst p
        exact ⟨hB'_target_mem, Or.inr (arc_target_mem_carrier BplusArc)⟩
  have hB'R :
      B'.carrier ∩ Rbeta =
        ({BplusArc.target} : Set (EuclideanSpace ℝ (Fin 2))) := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases hB'carrier_piece hp.1 with ⟨i, hi, hpPiece⟩
      have hp_eq := hpiece_Rbeta_inter i hi p hpPiece hp.2
      simpa [hp_eq]
    · intro p hp
      have hp_eq : p = BplusArc.target := by simpa using hp
      subst p
      exact ⟨hB'_target_mem, hytail⟩
  have hrelBad : Disjoint B'.relativeInterior Bad := by
    rw [Set.disjoint_left]
    intro p hpRel hpBad
    exact hB'rel_bad hpRel hpBad
  have hXnewB' :
      ∀ z : EuclideanSpace ℝ (Fin 2),
        z ∈ Xnew ↔ z ∈ B'.relativeInterior ∧ z ∈ H := by
    intro z
    constructor
    · intro hz
      have hzX := (hXnew z).1 hz
      rcases hzX.1 with ⟨i, hi, hzPieceRel⟩
      exact
        ⟨hpiece_subset_B' (Piece i) (hPiece_mem_of_le hi) hzPieceRel,
          hzX.2⟩
    · intro hz
      rcases hB'rel_H_pieceRel hz.1 hz.2 with ⟨i, hi, hzPieceRel⟩
      exact (hXnew z).2 ⟨⟨i, hi, hzPieceRel⟩, hz.2⟩
  have nonparallel_flip :
      ∀ (v a b : EuclideanSpace ℝ (Fin 2)),
        (¬ ∃ c : ℝ, v = c • (b - a)) →
          ¬ ∃ c : ℝ, v = c • (a - b) := by
    intro v a b h hbad
    rcases hbad with ⟨c, hc⟩
    apply h
    refine ⟨-c, ?_⟩
    simpa [sub_eq_add_neg, smul_add, smul_neg, neg_smul, add_comm] using hc
  have hclean :
      ∀ z : EuclideanSpace ℝ (Fin 2),
        z ∈ Xnew →
          z ∉ Bad ∧
            z ∉
              (K.points : Set (EuclideanSpace ℝ (Fin 2))) ∧
              ∃ j : ℕ,
                ∃ hj : j + 1 < B'.vertices.length,
                  z ∈ openSegment ℝ B'.vertices[j] B'.vertices[j + 1] ∧
                    ∃! s :
                      EuclideanSpace ℝ (Fin 2) ×
                        EuclideanSpace ℝ (Fin 2),
                      s ∈ K.segments ∧
                        z ∈ openSegment ℝ s.1 s.2 ∧
                          ¬ ∃ c : ℝ,
                            s.2 - s.1 =
                              c • (B'.vertices[j + 1] - B'.vertices[j]) := by
    intro z hz
    rcases hXnewClean z hz with ⟨hzBad, hzK, hsegdata⟩
    rcases hsegdata with ⟨i, hi, j, hj, hzopen, huniq⟩
    rcases hpiece_lift_B' (Piece i) (hPiece_mem_of_le hi) j hj with
      ⟨b, hb, hmatch⟩
    refine ⟨hzBad, hzK, ?_⟩
    refine ⟨b, hb, ?_⟩
    rcases hmatch with hsame | hrev
    · have hzopenB :
          z ∈ openSegment ℝ B'.vertices[b] B'.vertices[b + 1] := by
        simpa [hsame.1, hsame.2] using hzopen
      have huniqB :
          ∃! s :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            s ∈ K.segments ∧
              z ∈ openSegment ℝ s.1 s.2 ∧
                ¬ ∃ c : ℝ,
                  s.2 - s.1 =
                    c • (B'.vertices[b + 1] - B'.vertices[b]) := by
        simpa [hsame.1, hsame.2] using huniq
      exact ⟨hzopenB, huniqB⟩
    · have hzopenB :
          z ∈ openSegment ℝ B'.vertices[b] B'.vertices[b + 1] := by
        simpa [hrev.1, hrev.2, openSegment_symm] using hzopen
      have hpiece_to_B :
          ∀ s :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            (s ∈ K.segments ∧
              z ∈ openSegment ℝ s.1 s.2 ∧
                ¬ ∃ c : ℝ,
                  s.2 - s.1 =
                    c • ((Piece i).vertices[j + 1] -
                      (Piece i).vertices[j])) →
              s ∈ K.segments ∧
                z ∈ openSegment ℝ s.1 s.2 ∧
                  ¬ ∃ c : ℝ,
                    s.2 - s.1 =
                      c • (B'.vertices[b + 1] - B'.vertices[b]) := by
        intro s hs
        refine ⟨hs.1, hs.2.1, ?_⟩
        have hnp :=
          nonparallel_flip (s.2 - s.1) (Piece i).vertices[j]
            (Piece i).vertices[j + 1] hs.2.2
        simpa [hrev.1, hrev.2] using hnp
      have hB_to_piece :
          ∀ s :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            (s ∈ K.segments ∧
              z ∈ openSegment ℝ s.1 s.2 ∧
                ¬ ∃ c : ℝ,
                  s.2 - s.1 =
                    c • (B'.vertices[b + 1] - B'.vertices[b])) →
              s ∈ K.segments ∧
                z ∈ openSegment ℝ s.1 s.2 ∧
                  ¬ ∃ c : ℝ,
                    s.2 - s.1 =
                      c • ((Piece i).vertices[j + 1] -
                        (Piece i).vertices[j]) := by
        intro s hs
        refine ⟨hs.1, hs.2.1, ?_⟩
        have hnpB :
            ¬ ∃ c : ℝ,
              s.2 - s.1 =
                c • ((Piece i).vertices[j] - (Piece i).vertices[j + 1]) := by
          simpa [hrev.1, hrev.2] using hs.2.2
        exact
          nonparallel_flip (s.2 - s.1) (Piece i).vertices[j + 1]
            (Piece i).vertices[j] hnpB
      rcases huniq with ⟨s0, hs0, hunique⟩
      have huniqB :
          ∃! s :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            s ∈ K.segments ∧
              z ∈ openSegment ℝ s.1 s.2 ∧
                ¬ ∃ c : ℝ,
                  s.2 - s.1 =
                    c • (B'.vertices[b + 1] - B'.vertices[b]) := by
        refine ⟨s0, hpiece_to_B s0 hs0, ?_⟩
        intro s hs
        exact hunique s (hB_to_piece s hs)
      exact ⟨hzopenB, huniqB⟩
  exact ⟨hB'A, hB'old, hB'R, hrelBad, hXnewB', hcard, hclean⟩
