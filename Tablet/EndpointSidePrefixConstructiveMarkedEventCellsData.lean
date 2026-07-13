import Tablet.EndpointSidePrefixMarkedEventCellsData
import Tablet.EndpointSidePrefixSameBetaBlockData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixConstructiveMarkedEventCellsData]
structure EndpointSidePrefixConstructiveMarkedEventCellsData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T)
    extends EndpointSidePrefixMarkedEventCellsData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I where
-- BODY
  cellAccessPoint : ℕ → EuclideanSpace ℝ (Fin 2)
  cellExitPoint : ℕ → EuclideanSpace ℝ (Fin 2)
  cell_access_mem :
    ∀ i : ℕ, i < S.eventCount → cellAccessPoint i ∈ markedCell i
  cell_exit_mem :
    ∀ i : ℕ, i < S.eventCount → cellExitPoint i ∈ markedCell i
  source_gate_access_segment :
    ∀ i : ℕ, i < S.eventCount →
      segment ℝ (sourceGate i) (cellAccessPoint i) ⊆
        markedCell i ∪
          ({sourceGate i} : Set (EuclideanSpace ℝ (Fin 2)))
  target_gate_access_segment :
    ∀ i : ℕ, i < S.eventCount →
      segment ℝ (cellExitPoint i) (targetGate i) ⊆
        markedCell i ∪
          ({targetGate i} : Set (EuclideanSpace ℝ (Fin 2)))
  cell_polygonal_access :
    ∀ i : ℕ, i < S.eventCount →
      ∀ a : EuclideanSpace ℝ (Fin 2), a ∈ markedCell i →
        ∀ b : EuclideanSpace ℝ (Fin 2), b ∈ markedCell i →
          ∃ C : PolygonalArc,
            C.source = a ∧ C.target = b ∧ C.carrier ⊆ markedCell i
  initial_piece_available :
    ∃ C : PolygonalArc,
      C.source = Aarc.source ∧
        C.target = targetGate 0 ∧
          C.carrier ⊆
            markedCell 0 ∪
              ({Aarc.source, targetGate 0} :
                Set (EuclideanSpace ℝ (Fin 2))) ∧
            C.relativeInterior ⊆ markedCell 0
  ordinary_piece_available :
    ∀ i : ℕ, i ∈ S.ordinarySlotIndices →
      ∃ C : PolygonalArc,
        C.source = sourceGate i ∧
          C.target = targetGate i ∧
            C.carrier ⊆
              markedCell i ∪
                ({sourceGate i, targetGate i} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
              C.relativeInterior ∩ H =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                C.relativeInterior ∩
                    (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
                      Rbeta ∪ Bad) =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  nonbeta_crossing_piece_available :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          ∃ C : PolygonalArc,
            ∃ z : EuclideanSpace ℝ (Fin 2),
              C.source = sourceGate (S.nonBetaEventIndex p) ∧
                C.target = targetGate (S.nonBetaEventIndex p) ∧
                  C.carrier ⊆
                    markedCell (S.nonBetaEventIndex p) ∪
                      ({sourceGate (S.nonBetaEventIndex p),
                          targetGate (S.nonBetaEventIndex p)} :
                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                    C.relativeInterior ∩ H =
                      ({z} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                      z ∈ C.relativeInterior ∧
                        z ∈ H ∧
                          z ∉ Bad ∧
                            z ∉
                              (K.points :
                                Set (EuclideanSpace ℝ (Fin 2))) ∧
                              ∃ j : ℕ,
                                ∃ hj : j + 1 < C.vertices.length,
                                  z ∈
                                      openSegment ℝ
                                        C.vertices[j]
                                        C.vertices[j + 1] ∧
                                    ∃! s :
                                      EuclideanSpace ℝ (Fin 2) ×
                                        EuclideanSpace ℝ (Fin 2),
                                      s ∈ K.segments ∧
                                        z ∈ openSegment ℝ s.1 s.2 ∧
                                          ¬ ∃ c : ℝ,
                                            s.2 - s.1 =
                                              c •
                                                (C.vertices[j + 1] -
                                                  C.vertices[j])
  nonBetaPiece :
    EuclideanSpace ℝ (Fin 2) → PolygonalArc
  nonBetaChargePoint :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  nonbeta_piece_clean :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          (nonBetaPiece p).source = sourceGate (S.nonBetaEventIndex p) ∧
            (nonBetaPiece p).target = targetGate (S.nonBetaEventIndex p) ∧
              (nonBetaPiece p).carrier ⊆
                markedCell (S.nonBetaEventIndex p) ∪
                  ({sourceGate (S.nonBetaEventIndex p),
                      targetGate (S.nonBetaEventIndex p)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                (nonBetaPiece p).relativeInterior ∩ H =
                  ({nonBetaChargePoint p} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                  nonBetaChargePoint p ∈
                    (nonBetaPiece p).relativeInterior ∧
                    nonBetaChargePoint p ∈ H ∧
                      nonBetaChargePoint p ∉ Bad ∧
                        nonBetaChargePoint p ∉
                          (K.points :
                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                          ∃ j : ℕ,
                            ∃ hj : j + 1 < (nonBetaPiece p).vertices.length,
                              nonBetaChargePoint p ∈
                                  openSegment ℝ
                                    (nonBetaPiece p).vertices[j]
                                    (nonBetaPiece p).vertices[j + 1] ∧
                                ∃! s :
                                  EuclideanSpace ℝ (Fin 2) ×
                                    EuclideanSpace ℝ (Fin 2),
                                  s ∈ K.segments ∧
                                    nonBetaChargePoint p ∈
                                      openSegment ℝ s.1 s.2 ∧
                                      ¬ ∃ c : ℝ,
                                        s.2 - s.1 =
                                          c •
                                            ((nonBetaPiece p).vertices[j + 1] -
                                              (nonBetaPiece p).vertices[j])
  nonbeta_charge_injective :
    ∀ p q : EuclideanSpace ℝ (Fin 2),
      p ∈ XA → p ∉ Rbeta →
        q ∈ XA → q ∉ Rbeta →
          nonBetaChargePoint p = nonBetaChargePoint q → p = q
  same_beta_block_piece_available :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          ∃ C0 C1 C2 C3 C4 : PolygonalArc,
            Nonempty
              (EndpointSidePrefixSameBetaBlockData
                Aarc Barc BplusArc Rbeta H Bad p C0 C1 C2 C3 C4) ∧
              C0.carrier ⊆
                markedCell (S.sameBetaBypassIndex p - 2) ∪
                  ({sourceGate (S.sameBetaBypassIndex p - 2),
                      targetGate (S.sameBetaBypassIndex p - 2)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C1.carrier ⊆
                markedCell (S.sameBetaBypassIndex p - 1) ∪
                  ({sourceGate (S.sameBetaBypassIndex p - 1),
                      targetGate (S.sameBetaBypassIndex p - 1)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C2.carrier ⊆
                markedCell (S.sameBetaBypassIndex p) ∪
                  ({sourceGate (S.sameBetaBypassIndex p),
                      targetGate (S.sameBetaBypassIndex p)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C3.carrier ⊆
                markedCell (S.sameBetaBypassIndex p + 1) ∪
                  ({sourceGate (S.sameBetaBypassIndex p + 1),
                      targetGate (S.sameBetaBypassIndex p + 1)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C4.carrier ⊆
                markedCell (S.sameBetaBypassIndex p + 2) ∪
                  ({sourceGate (S.sameBetaBypassIndex p + 2),
                      targetGate (S.sameBetaBypassIndex p + 2)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C0.source = sourceGate (S.sameBetaBypassIndex p - 2) ∧
              C0.target = targetGate (S.sameBetaBypassIndex p - 2) ∧
              C1.source = sourceGate (S.sameBetaBypassIndex p - 1) ∧
              C1.target = targetGate (S.sameBetaBypassIndex p - 1) ∧
              C2.source = sourceGate (S.sameBetaBypassIndex p) ∧
              C2.target = targetGate (S.sameBetaBypassIndex p) ∧
              C3.source = sourceGate (S.sameBetaBypassIndex p + 1) ∧
              C3.target = targetGate (S.sameBetaBypassIndex p + 1) ∧
              C4.source = sourceGate (S.sameBetaBypassIndex p + 2) ∧
              C4.target = targetGate (S.sameBetaBypassIndex p + 2)
  terminal_incoming_piece_available :
    ∃ C : PolygonalArc,
      C.source = sourceGate S.terminalIncomingIndex ∧
        C.target = T.terminalGate Bad ∧
          C.carrier ⊆
            markedCell S.terminalIncomingIndex ∪
              ({sourceGate S.terminalIncomingIndex, T.terminalGate Bad} :
                Set (EuclideanSpace ℝ (Fin 2))) ∧
            C.relativeInterior ⊆ markedCell S.terminalIncomingIndex
  finalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  terminalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  finalReserved_compact : IsCompact finalReserved
  terminalReserved_compact : IsCompact terminalReserved
  terminal_region_final_reserved_disjoint :
    (T.terminalRegion Bad ∪
        ({T.terminalGate Bad} :
          Set (EuclideanSpace ℝ (Fin 2)))) ∩
        ((Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ H) ∪ Bad ∪ finalReserved) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_region_terminal_reserved_meets :
    (T.terminalRegion Bad ∪
        ({T.terminalGate Bad} :
          Set (EuclideanSpace ℝ (Fin 2)))) ∩ terminalReserved =
      ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_reserved_disjoint_Q :
    Qx ∩ terminalReserved =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  earlier_event_regions_subset_terminalReserved :
    ∀ i : ℕ, i < S.r →
      S.eventRegion i ∪
          ({S.eventSource i, S.eventTarget i} :
            Set (EuclideanSpace ℝ (Fin 2))) ⊆
        terminalReserved
  final_access_nonconsecutive_event_regions_subset_finalReserved :
    ∀ i : ℕ, i + 1 < S.r →
      S.eventRegion i ∪
          ({S.eventSource i, S.eventTarget i} :
            Set (EuclideanSpace ℝ (Fin 2))) ⊆
        finalReserved
  terminal_reserved_sets_available :
    ∃ FinalReserved TerminalReserved :
        Set (EuclideanSpace ℝ (Fin 2)),
      IsCompact FinalReserved ∧
        IsCompact TerminalReserved ∧
          (T.terminalRegion Bad ∪
              ({T.terminalGate Bad} :
                Set (EuclideanSpace ℝ (Fin 2)))) ∩
              ((Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
                  Rbeta ∪ H) ∪ Bad ∪ FinalReserved) =
            (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
            (T.terminalRegion Bad ∪
                ({T.terminalGate Bad} :
                  Set (EuclideanSpace ℝ (Fin 2)))) ∩ TerminalReserved =
              ({T.terminalGate Bad} :
                Set (EuclideanSpace ℝ (Fin 2))) ∧
              Qx ∩ TerminalReserved =
                (∅ : Set (EuclideanSpace ℝ (Fin 2)))
