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
  sorry
