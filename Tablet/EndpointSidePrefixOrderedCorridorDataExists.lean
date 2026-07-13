import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixOrderedCorridorData
import Tablet.EndpointSidePrefixOrderedCorridorDataFromComponents
import Tablet.EndpointSidePrefixRealizedPieceDataExists
import Tablet.EndpointSidePrefixTerminalAssemblyDataExists
import Tablet.EndpointSidePrefixTraversalScheduleDataExists
import Tablet.FinitePolygonalPerturbation
import Tablet.FinitePolygonalSet
import Tablet.IsolatedBranchComponentBypass
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalPathToPolygonalArc
import Tablet.PositiveSeparation
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixOrderedCorridorDataExists]
lemma EndpointSidePrefixOrderedCorridorDataExists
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
                                                                Nonempty
                                                                  (EndpointSidePrefixOrderedCorridorData
                                                                    Aarc Barc BplusArc
                                                                    Rbeta H Bad StartSector
                                                                    DeltaX Qx K XA T) := by
-- BODY
  intro hK hBad hKpts hAsrc hAtgt hBpsrc hAne hAtgt_ne hAsrc_ne
  intro hAB hABp hBBp hBplusH hRsub hytail hRtail hyA
  intro hXA hAno hXclean hlocal
  intro hStartOpen hStartConv hStartClosure hStartNot hStartDisj
  intro hxDelta hyDelta hBplusDelta hQsub hQconv hxQclosure hQnontriv
  intro hyQ hxnotQ hQold T hTerminal
  let I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T :=
    {
      hK := hK
      hBad := hBad
      hKpts := hKpts
      hAsrc := hAsrc
      hAtgt := hAtgt
      hBpsrc := hBpsrc
      hAne := hAne
      hAtgt_ne := hAtgt_ne
      hAsrc_ne := hAsrc_ne
      hAB := hAB
      hABp := hABp
      hBBp := hBBp
      hBplusH := hBplusH
      hRsub := hRsub
      hytail := hytail
      hRtail := hRtail
      hyA := hyA
      hXA := hXA
      hAno := hAno
      hXclean := hXclean
      hlocal := hlocal
      hStartOpen := hStartOpen
      hStartConv := hStartConv
      hStartClosure := hStartClosure
      hStartNot := hStartNot
      hStartDisj := hStartDisj
      hxDelta := hxDelta
      hyDelta := hyDelta
      hBplusDelta := hBplusDelta
      hQsub := hQsub
      hQconv := hQconv
      hxQclosure := hxQclosure
      hQnontriv := hQnontriv
      hyQ := hyQ
      hxnotQ := hxnotQ
      hQold := hQold
      hTerminal := hTerminal
    }
  rcases EndpointSidePrefixTerminalAssemblyDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I with ⟨S, P, hU⟩
  rcases hU with ⟨U⟩
  exact EndpointSidePrefixOrderedCorridorDataFromComponents
    Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T S P U
