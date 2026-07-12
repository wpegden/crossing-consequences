import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc
import Tablet.BigonCorridorChargeCardBound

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
  sorry
