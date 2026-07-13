import Tablet.BigonCorridorSideCopy
import Tablet.EndpointSidePrefixOrderedCorridorDataExists

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixConstruction]
lemma EndpointSidePrefixConstruction
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (hK : K.carrier = H)
    (hBad : Set.Finite Bad)
    (hKpts : (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad)
    (hAsrc : Aarc.source = Barc.source)
    (hAtgt : Aarc.target = Barc.target)
    (hBpsrc : BplusArc.source = Aarc.target)
    (hAne : Aarc.source ≠ Aarc.target)
    (hAtgt_ne : Aarc.target ≠ BplusArc.target)
    (hAsrc_ne : Aarc.source ≠ BplusArc.target)
    (hAB :
      Aarc.carrier ∩ Barc.carrier =
        ({Aarc.source, Aarc.target} : Set (EuclideanSpace ℝ (Fin 2))))
    (hABp :
      Aarc.carrier ∩ BplusArc.carrier =
        ({Aarc.target} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBBp :
      Barc.carrier ∩ BplusArc.carrier =
        ({Aarc.target} : Set (EuclideanSpace ℝ (Fin 2))))
    (hBplusH :
      BplusArc.carrier ∩ H =
        ({Aarc.target, BplusArc.target} :
          Set (EuclideanSpace ℝ (Fin 2))))
    (hRsub : Rbeta ⊆ H)
    (hytail : BplusArc.target ∈ Rbeta)
    (hRtail :
      Rbeta ∩ (Barc.carrier ∪ BplusArc.carrier) =
        ({BplusArc.target} : Set (EuclideanSpace ℝ (Fin 2))))
    (hyA : BplusArc.target ∉ Aarc.carrier)
    (hXA :
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ XA ↔
          p ∈
              Aarc.carrier \
                ({Aarc.source, Aarc.target} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
            p ∈ H)
    (hAno :
      ∀ p q : EuclideanSpace ℝ (Fin 2),
        p ≠ q →
          segment ℝ p q ⊆ Aarc.carrier ∩ H →
            False)
    (hXclean :
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ XA →
          p ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2))) ∧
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
                                Aarc.vertices[j]))
    (hlocal :
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ XA →
          ∃ s :
            EuclideanSpace ℝ (Fin 2) ×
              EuclideanSpace ℝ (Fin 2),
            ∃ ρ : ℝ,
              0 < ρ ∧
                s ∈ K.segments ∧
                  p ∈ openSegment ℝ s.1 s.2 ∧
                    Metric.ball p ρ ∩ H =
                      Metric.ball p ρ ∩ segment ℝ s.1 s.2 ∧
                      ((p ∈ Rbeta ∧
                          segment ℝ s.1 s.2 ⊆ Rbeta ∧
                          Metric.ball p ρ ∩ Rbeta =
                            Metric.ball p ρ ∩ segment ℝ s.1 s.2) ∨
                        (p ∉ Rbeta ∧
                          Metric.ball p ρ ∩ Rbeta =
                            (∅ : Set (EuclideanSpace ℝ (Fin 2))))))
    (hStartOpen : IsOpen StartSector)
    (hStartConv : Convex ℝ StartSector)
    (hStartClosure : Aarc.source ∈ closure StartSector)
    (hStartNot : Aarc.source ∉ StartSector)
    (hStartDisj :
      StartSector ∩
          (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ H ∪ Bad) =
        (∅ : Set (EuclideanSpace ℝ (Fin 2))))
    (hxDelta : Aarc.target ∈ DeltaX)
    (hyDelta : BplusArc.target ∈ DeltaX)
    (hBplusDelta : BplusArc.carrier ⊆ DeltaX)
    (hQsub : Qx ⊆ DeltaX)
    (hQconv : Convex ℝ Qx)
    (hxQclosure : Aarc.target ∈ closure Qx)
    (hQnontriv :
      ∃ q : EuclideanSpace ℝ (Fin 2),
        q ∈ Qx ∧ q ≠ BplusArc.target)
    (hyQ : BplusArc.target ∈ Qx)
    (hxnotQ : Aarc.target ∉ Qx)
    (hQold :
      Qx ∩
          (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ H) =
        ({BplusArc.target} : Set (EuclideanSpace ℝ (Fin 2))))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (hTerminal :
      ∀ Bad' : Set (EuclideanSpace ℝ (Fin 2)),
        Set.Finite Bad' →
          ∃ h : EuclideanSpace ℝ (Fin 2),
            ∃ Vin : Set (EuclideanSpace ℝ (Fin 2)),
              IsOpen Vin ∧
                Convex ℝ Vin ∧
                  h ∈ Vin ∧
                    h ≠ T.terminalGate Bad' ∧
                      h ∉
                          (Aarc.carrier ∪ Barc.carrier ∪
                            BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad') ∧
                        Vin ⊆ DeltaX ∧
                          Vin ∩ Qx =
                            (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                            Vin ∩
                                ((Aarc.carrier ∪ Barc.carrier ∪
                                      BplusArc.carrier ∪ Rbeta ∪ H) ∪
                                  Bad') =
                              (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                              T.terminalGate Bad' ∈ closure Vin ∧
                                T.terminalGate Bad' ∉ Vin ∧
                                  segment ℝ h (T.terminalGate Bad') ⊆
                                    Vin ∪
                                      ({T.terminalGate Bad'} :
                                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                                    openSegment ℝ h (T.terminalGate Bad') ⊆
                                      Vin ∧
                                      segment ℝ h (T.terminalGate Bad') ∩
                                          (T.terminalRegion Bad' ∪
                                            ({T.terminalGate Bad'} :
                                              Set
                                                (EuclideanSpace ℝ (Fin 2)))) =
                                        ({T.terminalGate Bad'} :
                                          Set (EuclideanSpace ℝ (Fin 2))) ∧
                                        closure Vin ∩
                                            closure (T.terminalRegion Bad') =
                                          ({T.terminalGate Bad'} :
                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                          Vin ∩ T.terminalRegion Bad' =
                                            (∅ :
                                              Set
                                                (EuclideanSpace ℝ (Fin 2)))) :
    ∃ B' : PolygonalArc,
      ∃ Xnew : Finset (EuclideanSpace ℝ (Fin 2)),
        B'.source = Aarc.source ∧
          B'.target = BplusArc.target ∧
            B'.carrier ∩ Aarc.carrier =
              ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
              B'.carrier ∩ (Barc.carrier ∪ BplusArc.carrier) =
                ({Aarc.source, BplusArc.target} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
                B'.carrier ∩ Rbeta =
                  ({BplusArc.target} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                  Disjoint B'.relativeInterior Bad ∧
                    (∀ z : EuclideanSpace ℝ (Fin 2),
                      z ∈ Xnew ↔ z ∈ B'.relativeInterior ∧ z ∈ H) ∧
                      Xnew.card ≤ XA.card ∧
                        ∀ z : EuclideanSpace ℝ (Fin 2),
                          z ∈ Xnew →
                            z ∉ Bad ∧
                              z ∉
                                (K.points :
                                  Set (EuclideanSpace ℝ (Fin 2))) ∧
                                ∃ j : ℕ,
                                  ∃ hj : j + 1 < B'.vertices.length,
                                    z ∈
                                        openSegment ℝ
                                          B'.vertices[j]
                                          B'.vertices[j + 1] ∧
                                      ∃! s :
                                        EuclideanSpace ℝ (Fin 2) ×
                                          EuclideanSpace ℝ (Fin 2),
                                        s ∈ K.segments ∧
                                          z ∈ openSegment ℝ s.1 s.2 ∧
                                            ¬ ∃ c : ℝ,
                                              s.2 - s.1 =
                                                c •
                                                  (B'.vertices[j + 1] -
                                                    B'.vertices[j]) := by
-- BODY
  sorry
