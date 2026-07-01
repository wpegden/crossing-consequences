import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.FinitePolygonalPerturbation
import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: EndpointSectorSideCorridor]
lemma EndpointSectorSideCorridor
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2))) :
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
                                      (∀ p : EuclideanSpace ℝ (Fin 2),
                                        p ∈ XA →
                                          p ∉
                                              (K.points :
                                                Set (EuclideanSpace ℝ (Fin 2))) ∧
                                            ∃ j : ℕ,
                                              ∃ hj : j + 1 < Aarc.vertices.length,
                                                p ∈
                                                    openSegment ℝ
                                                      Aarc.vertices[j]
                                                      Aarc.vertices[j + 1] ∧
                                              ∃! s :
                                                EuclideanSpace ℝ (Fin 2) ×
                                                  EuclideanSpace ℝ (Fin 2),
                                                s ∈ K.segments ∧
                                                  p ∈ openSegment ℝ s.1 s.2 ∧
                                                    ¬ ∃ c : ℝ,
                                                      s.2 - s.1 =
                                                        c •
                                                          (Aarc.vertices[j + 1] -
                                                            Aarc.vertices[j])) →
                                        (∀ p : EuclideanSpace ℝ (Fin 2),
                                          p ∈ XA →
                                            ∃ s :
                                              EuclideanSpace ℝ (Fin 2) ×
                                                EuclideanSpace ℝ (Fin 2),
                                              ∃ ρ : ℝ,
                                                0 < ρ ∧
                                                  s ∈ K.segments ∧
                                                    p ∈ openSegment ℝ s.1 s.2 ∧
                                                      Metric.ball p ρ ∩ H =
                                                        Metric.ball p ρ ∩
                                                          segment ℝ s.1 s.2 ∧
                                                        ((p ∈ Rbeta ∧
                                                            segment ℝ s.1 s.2 ⊆
                                                              Rbeta ∧
                                                              Metric.ball p ρ ∩ Rbeta =
                                                                Metric.ball p ρ ∩
                                                                  segment ℝ s.1 s.2) ∨
                                                          (p ∉ Rbeta ∧
                                                            Metric.ball p ρ ∩ Rbeta =
                                                              (∅ :
                                                                Set
                                                                  (EuclideanSpace ℝ
                                                                    (Fin 2)))))) →
                                      Aarc.source ∈ StartSector →
                                          StartSector ∩
                                                (Aarc.carrier ∪ Barc.carrier ∪
                                                  BplusArc.carrier ∪ Rbeta ∪
                                                    H ∪ Bad) =
                                              ({Aarc.source} :
                                                Set (EuclideanSpace ℝ (Fin 2))) →
                                              Aarc.target ∈ DeltaX →
                                                BplusArc.target ∈ DeltaX →
                                                  BplusArc.carrier ⊆ DeltaX →
                                                    Qx ⊆ DeltaX →
                                                      Convex ℝ Qx →
                                                        Aarc.target ∈ closure Qx →
                                                          (∃ q : EuclideanSpace ℝ (Fin 2),
                                                            q ∈ Qx ∧
                                                              q ≠ BplusArc.target) →
                                                            BplusArc.target ∈ Qx →
                                                              Aarc.target ∉ Qx →
                                                                Qx ∩
                                                                (Aarc.carrier ∪
                                                                  Barc.carrier ∪
                                                                    BplusArc.carrier ∪
                                                                      Rbeta ∪ H) =
                                                              ({BplusArc.target} :
                                                                Set
                                                                  (EuclideanSpace ℝ
                                                                    (Fin 2))) →
                                                                (∃ omega : EuclideanSpace ℝ (Fin 2),
                                                                  ∃ TerminalSide TerminalConnector :
                                                                    PolygonalArc,
                                                                    TerminalSide.source ∈ DeltaX ∧
                                                                      TerminalSide.source ∉ Qx ∧
                                                                      TerminalSide.source ∉
                                                                        (Aarc.carrier ∪
                                                                          Barc.carrier ∪
                                                                            BplusArc.carrier ∪
                                                                              Rbeta ∪ H ∪ Bad) ∧
                                                                        TerminalSide.target = omega ∧
                                                                          TerminalConnector.source =
                                                                            omega ∧
                                                                            TerminalConnector.target =
                                                                              BplusArc.target ∧
                                                                              omega ∈ Qx ∧
                                                                                omega ≠
                                                                                  BplusArc.target ∧
                                                                                  omega ∉ Bad ∧
                                                                                    TerminalSide.carrier ⊆
                                                                                      DeltaX ∧
                                                                                      TerminalSide.carrier ∩
                                                                                          Qx =
                                                                                        ({omega} :
                                                                                          Set
                                                                                            (EuclideanSpace ℝ
                                                                                              (Fin 2))) ∧
                                                                                        TerminalSide.relativeInterior ∩
                                                                                            (Aarc.carrier ∪
                                                                                              Barc.carrier ∪
                                                                                                BplusArc.carrier ∪
                                                                                                  Rbeta ∪ H ∪
                                                                                                    Bad) =
                                                                                          (∅ :
                                                                                            Set
                                                                                              (EuclideanSpace ℝ
                                                                                                (Fin 2))) ∧
                                                                                          TerminalConnector.carrier ⊆
                                                                                            Qx ∧
                                                                                            TerminalConnector.relativeInterior ∩
                                                                                                (Aarc.carrier ∪
                                                                                                  Barc.carrier ∪
                                                                                                    BplusArc.carrier ∪
                                                                                                      Rbeta ∪ H ∪
                                                                                                        Bad) =
                                                                                              (∅ :
                                                                                                Set
                                                                                                  (EuclideanSpace ℝ
                                                                                                    (Fin 2)))) →
                                                              ∃ n : ℕ,
                                                              ∃ Piece : ℕ → PolygonalArc,
                                                              ∃ Xnew :
                                                                Finset
                                                                  (EuclideanSpace ℝ
                                                                    (Fin 2)),
                                                              ∃ charge :
                                                                EuclideanSpace ℝ (Fin 2) →
                                                                  EuclideanSpace ℝ (Fin 2),
                                                                (Piece 0).source =
                                                                    Aarc.source ∧
                                                                  (Piece n).target =
                                                                      BplusArc.target ∧
                                                                    (∀ i : ℕ, i < n →
                                                                      (Piece i).target =
                                                                        (Piece (i + 1)).source) ∧
                                                                      (∀ i : ℕ, i < n →
                                                                        (Piece i).carrier ∩
                                                                            (Piece (i + 1)).carrier =
                                                                          ({(Piece i).target} :
                                                                            Set
                                                                              (EuclideanSpace ℝ
                                                                                (Fin 2)))) ∧
                                                                        (∀ i j : ℕ, i ≤ n → j ≤ n →
                                                                          i + 1 < j →
                                                                            Disjoint
                                                                              (Piece i).carrier
                                                                              (Piece j).carrier) ∧
                                                                          (∀ i : ℕ, i < n →
                                                                            (Piece i).target ∉
                                                                              (Aarc.carrier ∪
                                                                                Barc.carrier ∪
                                                                                  BplusArc.carrier ∪
                                                                                    Rbeta ∪ H ∪
                                                                                      Bad)) ∧
                                                                            (∀ i : ℕ, i ≤ n →
                                                                              (Piece i).relativeInterior ∩
                                                                                  (Aarc.carrier ∪
                                                                                    Barc.carrier ∪
                                                                                      BplusArc.carrier ∪
                                                                                        Rbeta ∪ Bad) =
                                                                                (∅ :
                                                                                  Set
                                                                                    (EuclideanSpace ℝ
                                                                                      (Fin 2)))) ∧
                                                                              (∀ z :
                                                                                EuclideanSpace ℝ (Fin 2),
                                                                                z ∈ Xnew ↔
                                                                                  (∃ i : ℕ,
                                                                                    i ≤ n ∧
                                                                                      z ∈
                                                                                        (Piece i).relativeInterior) ∧
                                                                                    z ∈ H) ∧
                                                                                (∀ z :
                                                                                  EuclideanSpace ℝ
                                                                                    (Fin 2),
                                                                                  z ∈ Xnew →
                                                                                    charge z ∈ XA ∧
                                                                                      charge z ∉ Rbeta) ∧
                                                                                  (∀ z w :
                                                                                    EuclideanSpace ℝ
                                                                                      (Fin 2),
                                                                                    z ∈ Xnew →
                                                                                      w ∈ Xnew →
                                                                                        charge z = charge w →
                                                                                          z = w) ∧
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
                                                                                                                    (Piece i).vertices[j])) ∧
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
                                                                                                          (Fin 2)))) ∧
                                                                                        ∃ m : ℕ,
                                                                                          m + 1 = n ∧
                                                                                            (Piece n).carrier ⊆ Qx ∧
                                                                                              (Piece n).source ∈ Qx ∧
                                                                                                (Piece n).source ≠
                                                                                                  BplusArc.target ∧
                                                                                                  (Piece m).carrier ∩ Qx =
                                                                                                    ({(Piece n).source} :
                                                                                                      Set
                                                                                                        (EuclideanSpace ℝ
                                                                                                          (Fin 2))) := by
-- BODY
  sorry
