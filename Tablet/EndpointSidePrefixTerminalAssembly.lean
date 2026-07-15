import Tablet.EndpointSidePrefixAttachment
import Tablet.StraightSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTerminalAssembly]
lemma EndpointSidePrefixTerminalAssembly
    (Aarc Barc BplusArc P predecessor approach : PolygonalArc)
    (SelectedSide Rbeta H Bad StartSector DeltaX Qx
      TerminalSideRegion TerminalBridgeRegion Vin :
        Set (EuclideanSpace ℝ (Fin 2)))
    (terminalGate terminalSideSource quadrantGate h lastGate :
      EuclideanSpace ℝ (Fin 2))
    (K : FinitePolygonalSet)
    (XA xClean : Finset (EuclideanSpace ℝ (Fin 2)))
    (charge : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    K.carrier = H →
      Disjoint Aarc.carrier Rbeta →
        Aarc.source ∉ SelectedSide →
          Aarc.source ≠ BplusArc.target →
            terminalGate ∉ SelectedSide →
            SelectedSide ∩
                (closure TerminalSideRegion ∪
                  closure TerminalBridgeRegion ∪ closure Qx) =
              (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
              TerminalSideRegion ⊆ DeltaX →
                TerminalBridgeRegion ⊆ DeltaX →
                  Qx ⊆ DeltaX →
            P.source = Aarc.source →
          P.target = predecessor.source →
            P.carrier ⊆
              SelectedSide ∪
                ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2))) →
              P.relativeInterior ∩
                  (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
                    Rbeta ∪ Bad) =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
              Set.Finite
                (P.carrier ∩
                  (predecessor.carrier ∪ approach.carrier ∪
                    segment ℝ h terminalGate)) →
                (∃ hfirst : 0 + 1 < P.vertices.length,
                  segment ℝ P.vertices[0] P.vertices[1] ⊆
                      StartSector ∪
                        ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                    openSegment ℝ P.vertices[0] P.vertices[1] ⊆ StartSector) →
                (∀ z : EuclideanSpace ℝ (Fin 2),
                  z ∈ xClean ↔ z ∈ P.relativeInterior ∧ z ∈ H) →
                  (∀ z : EuclideanSpace ℝ (Fin 2),
                    z ∈ xClean → charge z ∈ XA) →
                    (∀ z w : EuclideanSpace ℝ (Fin 2),
                      z ∈ xClean → w ∈ xClean →
                        charge z = charge w → z = w) →
                      (∀ z : EuclideanSpace ℝ (Fin 2),
                        z ∈ xClean →
                          z ∉ Bad ∧
                            z ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2))) ∧
                              ∃ j : ℕ,
                                ∃ hj : j + 1 < P.vertices.length,
                                  z ∈ openSegment ℝ
                                      P.vertices[j] P.vertices[j + 1] ∧
                                    ∃! s :
                                      EuclideanSpace ℝ (Fin 2) ×
                                        EuclideanSpace ℝ (Fin 2),
                                      s ∈ K.segments ∧
                                        z ∈ openSegment ℝ s.1 s.2 ∧
                                          ¬ ∃ c : ℝ,
                                            s.2 - s.1 =
                                              c • (P.vertices[j + 1] - P.vertices[j])) →
                        predecessor.carrier ⊆ SelectedSide ∩ Vin →
                          approach.carrier ⊆ SelectedSide ∩ Vin →
                            predecessor.target = lastGate →
                              approach.source = lastGate →
                                predecessor.carrier ∩ approach.carrier =
                                  ({lastGate} : Set (EuclideanSpace ℝ (Fin 2))) →
                                  approach.target = h →
                                    approach.carrier ∩ segment ℝ h terminalGate =
                                      ({h} : Set (EuclideanSpace ℝ (Fin 2))) →
                                      Disjoint predecessor.carrier
                                        (segment ℝ h terminalGate) →
                                        h ∈ Vin →
                                          h ≠ terminalGate →
                                            h ∉
                                              (Aarc.carrier ∪ Barc.carrier ∪
                                                BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) →
                                            Vin ⊆ SelectedSide →
                                              Vin ⊆ DeltaX →
                                                Vin ∩ Qx =
                                                  (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                  Vin ∩
                                                      ((Aarc.carrier ∪ Barc.carrier ∪
                                                          BplusArc.carrier ∪ Rbeta ∪ H) ∪ Bad) =
                                                    (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                    terminalGate ∈ closure Vin →
                                                      terminalGate ∉ Vin →
                                                        segment ℝ h terminalGate ⊆
                                                          Vin ∪
                                                            ({terminalGate} :
                                                              Set (EuclideanSpace ℝ (Fin 2))) →
                                                          openSegment ℝ h terminalGate ⊆ Vin →
                                                            segment ℝ h terminalGate ∩
                                                                (TerminalSideRegion ∪
                                                                  ({terminalGate} :
                                                                    Set (EuclideanSpace ℝ (Fin 2)))) =
                                                              ({terminalGate} :
                                                                Set (EuclideanSpace ℝ (Fin 2))) →
                                                            closure Vin ∩
                                                                closure TerminalSideRegion =
                                                              ({terminalGate} :
                                                                Set (EuclideanSpace ℝ (Fin 2))) →
                                                              closure Vin ∩
                                                                  closure TerminalBridgeRegion =
                                                                (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                              terminalGate ∈ DeltaX →
                                                                terminalGate ∉ Qx →
                                                                  terminalSideSource ∈ DeltaX →
                                                                    terminalGate ≠ terminalSideSource →
                                                                      segment ℝ terminalGate terminalSideSource ⊆
                                                                        TerminalSideRegion ∪
                                                                          ({terminalGate, terminalSideSource} :
                                                                            Set (EuclideanSpace ℝ (Fin 2))) →
                                                                        openSegment ℝ terminalGate terminalSideSource ⊆
                                                                          TerminalSideRegion →
                                                                          (TerminalSideRegion ∪
                                                                              ({terminalGate, terminalSideSource} :
                                                                                Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                                                              ((Aarc.carrier ∪ Barc.carrier ∪
                                                                                  BplusArc.carrier ∪ Rbeta ∪ H) ∪ Bad) =
                                                                            (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                            terminalSideSource ≠ quadrantGate →
                                                                              segment ℝ terminalSideSource quadrantGate ⊆
                                                                                TerminalBridgeRegion ∪
                                                                                  ({terminalSideSource, quadrantGate} :
                                                                                    Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                openSegment ℝ terminalSideSource quadrantGate ⊆
                                                                                  TerminalBridgeRegion →
                                                                                  (TerminalBridgeRegion ∪
                                                                                      ({terminalSideSource, quadrantGate} :
                                                                                        Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                                                                      ((Aarc.carrier ∪ Barc.carrier ∪
                                                                                          BplusArc.carrier ∪ Rbeta ∪ H) ∪ Bad) =
                                                                                    (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                    quadrantGate ∈ Qx →
                                                                                      quadrantGate ≠ BplusArc.target →
                                                                                        segment ℝ terminalSideSource quadrantGate ∩ Qx =
                                                                                          ({quadrantGate} :
                                                                                            Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                        closure TerminalSideRegion ∩
                                                                                            closure TerminalBridgeRegion =
                                                                                          ({terminalSideSource} :
                                                                                            Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                          closure TerminalSideRegion ∩ closure Qx =
                                                                                            (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                            closure TerminalBridgeRegion ∩ closure Qx =
                                                                                              ({quadrantGate} :
                                                                                                Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                              segment ℝ quadrantGate BplusArc.target ⊆ Qx →
                                                                                                openSegment ℝ quadrantGate BplusArc.target ∩
                                                                                                    ((Aarc.carrier ∪ Barc.carrier ∪
                                                                                                        BplusArc.carrier ∪ Rbeta ∪ H) ∪ Bad) =
                                                                                                  (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ E : EndpointSidePrefixAttachment
          Aarc Barc BplusArc Rbeta H Bad DeltaX Qx K XA,
        (E.prefixPiece 0).source = Aarc.source ∧
          (E.prefixPiece 0).carrier ⊆
              StartSector ∪
                ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            (E.prefixPiece 0).relativeInterior ⊆ StartSector ∧
              3 ≤ E.r ∧
                ∃ h' lastGate' : EuclideanSpace ℝ (Fin 2),
                  ∃ Vin' : Set (EuclideanSpace ℝ (Fin 2)),
                    (E.prefixPiece (E.r - 3)).carrier ⊆ SelectedSide ∩ Vin' ∧
                      (E.prefixPiece (E.r - 2)).carrier ⊆ SelectedSide ∩ Vin' ∧
                        (E.prefixPiece (E.r - 3)).target = lastGate' ∧
                          (E.prefixPiece (E.r - 2)).source = lastGate' ∧
                            (E.prefixPiece (E.r - 3)).carrier ∩
                                (E.prefixPiece (E.r - 2)).carrier =
                              ({lastGate'} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                              (E.prefixPiece (E.r - 2)).target = h' ∧
                                (E.prefixPiece (E.r - 1)).source = h' ∧
                                  (E.prefixPiece (E.r - 1)).target = terminalGate ∧
                                    (E.prefixPiece (E.r - 2)).carrier ∩
                                        (E.prefixPiece (E.r - 1)).carrier =
                                      ({h'} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                      (E.prefixPiece (E.r - 1)).carrier =
                                        segment ℝ h' terminalGate ∧
                                        Disjoint
                                          (E.prefixPiece (E.r - 3)).carrier
                                          (E.prefixPiece (E.r - 1)).carrier ∧
                                          (E.prefixPiece E.r).source = terminalGate ∧
                                            (E.prefixPiece (E.r - 1)).carrier ∩
                                                (E.prefixPiece E.r).carrier =
                                              ({terminalGate} :
                                                Set (EuclideanSpace ℝ (Fin 2))) ∧
                                              (E.prefixPiece E.r).carrier =
                                                segment ℝ terminalGate terminalSideSource ∧
                                                E.terminalSide.carrier =
                                                  segment ℝ terminalSideSource quadrantGate ∧
                                                  E.terminalConnector.carrier =
                                                    segment ℝ quadrantGate BplusArc.target := by
-- BODY
  sorry
