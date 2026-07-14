import Tablet.EndpointSidePrefixAttachment
import Tablet.FinitePolygonalPerturbation
import Tablet.FinitePolygonalSet
import Tablet.IsolatedBranchComponentBypass
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalSideStrips
import Tablet.PolygonalPathToPolygonalArc
import Tablet.PositiveSeparation
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixConstruction]
lemma EndpointSidePrefixConstruction
    (Aarc Barc BplusArc : PolygonalArc)
    (S : PolygonalSideStrips Aarc)
    (SelectedSide : Set (EuclideanSpace ℝ (Fin 2)))
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2))) :
    K.carrier = H →
      Set.Finite Bad →
        (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
      (SelectedSide = S.leftStrip ∨ SelectedSide = S.rightStrip) →
        Aarc.source ∈ closure SelectedSide →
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
                                          IsOpen StartSector →
                                            Convex ℝ StartSector →
                                              Aarc.source ∈ closure StartSector →
                                                Aarc.source ∉ StartSector →
                                                  StartSector ∩
                                                  (Aarc.carrier ∪ Barc.carrier ∪
                                                    BplusArc.carrier ∪ Rbeta ∪
                                                      H ∪ Bad) =
                                                (∅ :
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
                                                                (T : TerminalSectorAccess
                                                                  (Aarc.carrier ∪
                                                                    Barc.carrier ∪
                                                                      BplusArc.carrier ∪
                                                                        Rbeta ∪ H)
                                                                  DeltaX Qx
                                                                  BplusArc.target) →
                                                                  (∀ Bad' : Set (EuclideanSpace ℝ (Fin 2)),
                                                                    Set.Finite Bad' →
                                                                      ∃ h : EuclideanSpace ℝ (Fin 2),
                                                                        ∃ Vin : Set (EuclideanSpace ℝ (Fin 2)),
                                                                          ∃ predecessor : PolygonalArc,
                                                                            ∃ approach : PolygonalArc,
                                                                              ∃ lastGate : EuclideanSpace ℝ (Fin 2),
                                                                          predecessor.carrier ⊆ SelectedSide ∩ Vin ∧
                                                                            approach.carrier ⊆ SelectedSide ∩ Vin ∧
                                                                              predecessor.target = lastGate ∧
                                                                                approach.source = lastGate ∧
                                                                                  predecessor.carrier ∩ approach.carrier =
                                                                                    ({lastGate} :
                                                                                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                    approach.target = h ∧
                                                                                      approach.carrier ∩
                                                                                          segment ℝ h (T.terminalGate Bad') =
                                                                                        ({h} :
                                                                                          Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                        Disjoint predecessor.carrier
                                                                                          (segment ℝ h
                                                                                            (T.terminalGate Bad')) ∧
                                                                          IsOpen Vin ∧
                                                                            Convex ℝ Vin ∧
                                                                              h ∈ Vin ∧
                                                                                h ≠ T.terminalGate Bad' ∧
                                                                                  h ∉
                                                                                      (Aarc.carrier ∪
                                                                                        Barc.carrier ∪
                                                                                          BplusArc.carrier ∪
                                                                                            Rbeta ∪ H ∪ Bad') ∧
                                                                                    Vin ⊆ DeltaX ∧
                                                                                      Vin ∩ Qx =
                                                                                        (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                        Vin ∩
                                                                                            ((Aarc.carrier ∪
                                                                                                  Barc.carrier ∪
                                                                                                    BplusArc.carrier ∪
                                                                                                      Rbeta ∪ H) ∪
                                                                                              Bad') =
                                                                                          (∅ :
                                                                                            Set
                                                                                              (EuclideanSpace ℝ
                                                                                                (Fin 2))) ∧
                                                                                          T.terminalGate Bad' ∈ closure Vin ∧
                                                                                            T.terminalGate Bad' ∉ Vin ∧
                                                                                              segment ℝ h (T.terminalGate Bad') ⊆
                                                                                                Vin ∪
                                                                                                  ({T.terminalGate Bad'} :
                                                                                                    Set
                                                                                                      (EuclideanSpace ℝ
                                                                                                        (Fin 2))) ∧
                                                                                                openSegment ℝ h (T.terminalGate Bad') ⊆
                                                                                                  Vin ∧
                                                                                                  segment ℝ h (T.terminalGate Bad') ∩
                                                                                                      (T.terminalRegion Bad' ∪
                                                                                                        ({T.terminalGate Bad'} :
                                                                                                          Set
                                                                                                            (EuclideanSpace ℝ
                                                                                                              (Fin 2)))) =
                                                                                                    ({T.terminalGate Bad'} :
                                                                                                      Set
                                                                                                        (EuclideanSpace ℝ
                                                                                                          (Fin 2))) ∧
                                                                                                    closure Vin ∩
                                                                                                        closure (T.terminalRegion Bad') =
                                                                                                      ({T.terminalGate Bad'} :
                                                                                                        Set
                                                                                                          (EuclideanSpace ℝ
                                                                                                            (Fin 2))) ∧
                                                                                                      Vin ∩ T.terminalRegion Bad' =
                                                                                                        (∅ :
                                                                                                          Set
                                                                                                            (EuclideanSpace ℝ
                                                                                                              (Fin 2)))) →
                                                                ∃ E :
                                                                  EndpointSidePrefixAttachment
                                                                    Aarc Barc BplusArc
                                                                    Rbeta H Bad DeltaX Qx
                                                                    K XA,
                                                                  (E.prefixPiece 0).source =
                                                                      Aarc.source ∧
                                                                    (E.prefixPiece 0).carrier ⊆
                                                                        StartSector ∪
                                                                          ({Aarc.source} :
                                                                            Set
                                                                              (EuclideanSpace ℝ
                                                                                (Fin 2))) ∧
                                                                      (E.prefixPiece 0).relativeInterior ⊆
                                                                        StartSector ∧
                                                                        3 ≤ E.r ∧
                                                                          ∃ h lastGate :
                                                                              EuclideanSpace ℝ (Fin 2),
                                                                            ∃ Vin : Set (EuclideanSpace ℝ (Fin 2)),
                                                                              (E.prefixPiece (E.r - 3)).carrier ⊆
                                                                                  SelectedSide ∩ Vin ∧
                                                                                (E.prefixPiece (E.r - 2)).carrier ⊆
                                                                                    SelectedSide ∩ Vin ∧
                                                                                  (E.prefixPiece (E.r - 3)).target =
                                                                                      lastGate ∧
                                                                                    (E.prefixPiece (E.r - 2)).source =
                                                                                        lastGate ∧
                                                                                      (E.prefixPiece (E.r - 3)).carrier ∩
                                                                                          (E.prefixPiece (E.r - 2)).carrier =
                                                                                        ({lastGate} :
                                                                                          Set
                                                                                            (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                        (E.prefixPiece (E.r - 2)).target = h ∧
                                                                                          (E.prefixPiece (E.r - 1)).source = h ∧
                                                                                            (E.prefixPiece (E.r - 1)).target =
                                                                                                T.terminalGate Bad ∧
                                                                                              (E.prefixPiece (E.r - 2)).carrier ∩
                                                                                                  (E.prefixPiece (E.r - 1)).carrier =
                                                                                                ({h} :
                                                                                                  Set
                                                                                                    (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                (E.prefixPiece (E.r - 1)).carrier =
                                                                                                  segment ℝ h
                                                                                                    (T.terminalGate Bad) ∧
                                                                                                  Disjoint
                                                                                                    (E.prefixPiece (E.r - 3)).carrier
                                                                                                    (E.prefixPiece (E.r - 1)).carrier ∧
                                                                                                  (E.prefixPiece E.r).source =
                                                                                                      T.terminalGate Bad ∧
                                                                                                    (E.prefixPiece (E.r - 1)).carrier ∩
                                                                                                        (E.prefixPiece E.r).carrier =
                                                                                                      ({T.terminalGate Bad} :
                                                                                                        Set
                                                                                                          (EuclideanSpace ℝ (Fin 2))) := by
-- BODY
  sorry
