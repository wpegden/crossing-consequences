import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixTraversalScheduleData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixMarkedEventCellsData]
structure EndpointSidePrefixMarkedEventCellsData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T) where
-- BODY
  S : EndpointSidePrefixTraversalScheduleData
    Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T
  sideRegion : Set (EuclideanSpace ℝ (Fin 2))
  markedCell : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  sourceGate : ℕ → EuclideanSpace ℝ (Fin 2)
  targetGate : ℕ → EuclideanSpace ℝ (Fin 2)
  sideRegion_open : IsOpen sideRegion
  sideRegion_disjoint_A : Disjoint sideRegion Aarc.carrier
  sideRegion_adheres_A : Aarc.relativeInterior ⊆ closure sideRegion
  marked_cell_eq_event :
    ∀ i : ℕ, i < S.eventCount → markedCell i = S.eventRegion i
  sourceGate_eq_event :
    ∀ i : ℕ, i < S.eventCount → sourceGate i = S.eventSource i
  targetGate_eq_event :
    ∀ i : ℕ, i < S.eventCount → targetGate i = S.eventTarget i
  marked_cell_open :
    ∀ i : ℕ, i < S.eventCount → IsOpen (markedCell i)
  sourceGate_mem_cell_closure :
    ∀ i : ℕ, i < S.eventCount → sourceGate i ∈ closure (markedCell i)
  targetGate_mem_cell_closure :
    ∀ i : ℕ, i < S.eventCount → targetGate i ∈ closure (markedCell i)
  prefix_event_consecutive_gates :
    ∀ i : ℕ, i < S.r → targetGate i = sourceGate (i + 1)
  nonconsecutive_marked_cells_disjoint :
    ∀ i j : ℕ, i < S.eventCount → j < S.eventCount → i + 1 < j →
      Disjoint (markedCell i) (markedCell j)
  nonconsecutive_marked_cell_closures_disjoint :
    ∀ i j : ℕ, i < S.eventCount → j < S.eventCount → i + 1 < j →
      Disjoint (closure (markedCell i)) (closure (markedCell j))
  initial_cell_subset_start : markedCell 0 ⊆ StartSector
  initial_source_mem_cell_closure : Aarc.source ∈ closure (markedCell 0)
  initial_cell_source : sourceGate 0 = Aarc.source
  ordinary_cell_subset_side :
    ∀ i : ℕ, i ∈ S.ordinarySlotIndices → markedCell i ⊆ sideRegion
  ordinary_cell_avoids_old :
    ∀ i : ℕ, i ∈ S.ordinarySlotIndices →
      markedCell i ∩
          (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ H ∪ Bad) =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  nonbeta_marked_index :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          S.nonBetaEventIndex p ≤ S.r ∧
            S.eventKind (S.nonBetaEventIndex p) =
              EndpointSidePrefixEventKind.nonBetaCrossing
  nonbeta_marked_cell_model :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          ∃ s :
            EuclideanSpace ℝ (Fin 2) ×
              EuclideanSpace ℝ (Fin 2),
            ∃ ρ : ℝ,
              0 < ρ ∧
                s ∈ K.segments ∧
                  p ∈ openSegment ℝ s.1 s.2 ∧
                    markedCell (S.nonBetaEventIndex p) ⊆
                        Metric.ball p ρ ∧
                      Metric.ball p ρ ∩ H =
                          Metric.ball p ρ ∩ segment ℝ s.1 s.2 ∧
                        Metric.ball p ρ ∩ Rbeta =
                          (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  same_beta_marked_index :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          S.sameBetaEventIndex p = S.sameBetaBypassIndex p
  same_beta_marked_block :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          1 < S.sameBetaBypassIndex p ∧
            S.sameBetaBypassIndex p + 2 ≤ S.r ∧
              S.eventKind (S.sameBetaBypassIndex p - 2) =
                  EndpointSidePrefixEventKind.sameBetaLeftSlot ∧
                S.eventKind (S.sameBetaBypassIndex p - 1) =
                    EndpointSidePrefixEventKind.sameBetaInputSlot ∧
                  S.eventKind (S.sameBetaBypassIndex p) =
                      EndpointSidePrefixEventKind.sameBetaBypassCore ∧
                    S.eventKind (S.sameBetaBypassIndex p + 1) =
                        EndpointSidePrefixEventKind.sameBetaOutputSlot ∧
                      S.eventKind (S.sameBetaBypassIndex p + 2) =
                        EndpointSidePrefixEventKind.sameBetaRightSlot
  same_beta_marked_cell_model :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          ∃ s :
            EuclideanSpace ℝ (Fin 2) ×
              EuclideanSpace ℝ (Fin 2),
            ∃ ρ : ℝ,
              0 < ρ ∧
                s ∈ K.segments ∧
                  p ∈ openSegment ℝ s.1 s.2 ∧
                    markedCell (S.sameBetaBypassIndex p - 2) ⊆
                        Metric.ball p ρ ∧
                      markedCell (S.sameBetaBypassIndex p - 1) ⊆
                          Metric.ball p ρ ∧
                        markedCell (S.sameBetaBypassIndex p) ⊆
                            Metric.ball p ρ ∧
                          markedCell (S.sameBetaBypassIndex p + 1) ⊆
                              Metric.ball p ρ ∧
                            markedCell (S.sameBetaBypassIndex p + 2) ⊆
                                Metric.ball p ρ ∧
                              segment ℝ s.1 s.2 ⊆ Rbeta ∧
                                Metric.ball p ρ ∩ Rbeta =
                                  Metric.ball p ρ ∩ segment ℝ s.1 s.2
  terminal_access_last : S.terminalAccessIndex = S.r
  terminal_access_follows_incoming :
    S.terminalAccessIndex = S.terminalIncomingIndex + 1
  terminal_incoming_target_gate :
    targetGate S.terminalIncomingIndex = T.terminalGate Bad
  terminal_incoming_source_mem :
    sourceGate S.terminalIncomingIndex ∈ markedCell S.terminalIncomingIndex
  terminal_incoming_source_avoid :
    sourceGate S.terminalIncomingIndex ∉
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
        Rbeta ∪ H ∪ Bad)
  terminal_incoming_cell_convex :
    Convex ℝ (markedCell S.terminalIncomingIndex)
  terminal_incoming_cell_subset_delta :
    markedCell S.terminalIncomingIndex ⊆ DeltaX
  terminal_incoming_cell_disjoint_Q :
    markedCell S.terminalIncomingIndex ∩ Qx =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_cell_disjoint_old_bad :
    markedCell S.terminalIncomingIndex ∩
        ((Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ H) ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_gate_mem_incoming_closure :
    T.terminalGate Bad ∈ closure (markedCell S.terminalIncomingIndex)
  terminal_gate_not_mem_incoming :
    T.terminalGate Bad ∉ markedCell S.terminalIncomingIndex
  terminal_incoming_segment_subset :
    segment ℝ (sourceGate S.terminalIncomingIndex) (T.terminalGate Bad) ⊆
      markedCell S.terminalIncomingIndex ∪
        ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_openSegment_subset :
    openSegment ℝ (sourceGate S.terminalIncomingIndex) (T.terminalGate Bad) ⊆
      markedCell S.terminalIncomingIndex
  terminal_incoming_segment_meets_terminal_region :
    segment ℝ (sourceGate S.terminalIncomingIndex) (T.terminalGate Bad) ∩
        (T.terminalRegion Bad ∪
          ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_closure_terminal_meets :
    closure (markedCell S.terminalIncomingIndex) ∩
        closure (T.terminalRegion Bad) =
      ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_cell_terminal_disjoint :
    markedCell S.terminalIncomingIndex ∩ T.terminalRegion Bad =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_access_cell :
    markedCell S.terminalAccessIndex = T.terminalRegion Bad
  terminal_access_source_gate :
    sourceGate S.terminalAccessIndex = T.terminalGate Bad
