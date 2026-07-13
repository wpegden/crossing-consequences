import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixTraversalScheduleData
import Tablet.PolygonalPath

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixFiniteCorridorCellData]
structure EndpointSidePrefixFiniteCorridorCellData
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
  cell : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  sourceGate : ℕ → EuclideanSpace ℝ (Fin 2)
  targetGate : ℕ → EuclideanSpace ℝ (Fin 2)
  sideRegion_open : IsOpen sideRegion
  sideRegion_disjoint_A : Disjoint sideRegion Aarc.carrier
  sideRegion_adheres_A : Aarc.relativeInterior ⊆ closure sideRegion
  cell_eq_event :
    ∀ i : ℕ, i < S.eventCount → cell i = S.eventRegion i
  sourceGate_eq_event :
    ∀ i : ℕ, i < S.eventCount → sourceGate i = S.eventSource i
  targetGate_eq_event :
    ∀ i : ℕ, i < S.eventCount → targetGate i = S.eventTarget i
  cell_open :
    ∀ i : ℕ, i < S.eventCount → IsOpen (cell i)
  sourceGate_mem_cell_closure :
    ∀ i : ℕ, i < S.eventCount → sourceGate i ∈ closure (cell i)
  targetGate_mem_cell_closure :
    ∀ i : ℕ, i < S.eventCount → targetGate i ∈ closure (cell i)
  prefix_consecutive_gates :
    ∀ i : ℕ, i < S.r → targetGate i = sourceGate (i + 1)
  nonconsecutive_cells_disjoint :
    ∀ i j : ℕ, i < S.eventCount → j < S.eventCount → i + 1 < j →
      Disjoint (cell i) (cell j)
  nonconsecutive_cell_closures_disjoint :
    ∀ i j : ℕ, i < S.eventCount → j < S.eventCount → i + 1 < j →
      Disjoint (closure (cell i)) (closure (cell j))
  initial_index_preterminal : 0 < S.r
  initial_cell_subset_start : cell 0 ⊆ StartSector
  initial_source_mem_cell_closure : Aarc.source ∈ closure (cell 0)
  initial_cell_source : sourceGate 0 = Aarc.source
  ordinary_corridor_cell :
    ∀ i : ℕ, i ∈ S.ordinarySlotIndices →
      i < S.r ∧
        (S.eventKind i = EndpointSidePrefixEventKind.ordinarySideSlot ∨
          S.eventKind i = EndpointSidePrefixEventKind.bendConnector) ∧
        cell i ⊆ sideRegion ∧
        cell i ∩
            (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
              Rbeta ∪ H ∪ Bad) =
          (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  nonbeta_corridor_cell :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          S.nonBetaEventIndex p < S.r ∧
            S.eventKind (S.nonBetaEventIndex p) =
              EndpointSidePrefixEventKind.nonBetaCrossing ∧
            ∃ s :
              EuclideanSpace ℝ (Fin 2) ×
                EuclideanSpace ℝ (Fin 2),
              ∃ ρ : ℝ,
                0 < ρ ∧
                  s ∈ K.segments ∧
                    p ∈ openSegment ℝ s.1 s.2 ∧
                      cell (S.nonBetaEventIndex p) ⊆
                          Metric.ball p ρ ∧
                        Metric.ball p ρ ∩ H =
                            Metric.ball p ρ ∩ segment ℝ s.1 s.2 ∧
                          Metric.ball p ρ ∩ Rbeta =
                            (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  same_beta_corridor_block :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          1 < S.sameBetaBypassIndex p ∧
            S.sameBetaBypassIndex p + 2 < S.r ∧
              S.eventKind (S.sameBetaBypassIndex p - 2) =
                  EndpointSidePrefixEventKind.sameBetaLeftSlot ∧
                S.eventKind (S.sameBetaBypassIndex p - 1) =
                    EndpointSidePrefixEventKind.sameBetaInputSlot ∧
                  S.eventKind (S.sameBetaBypassIndex p) =
                      EndpointSidePrefixEventKind.sameBetaBypassCore ∧
                    S.eventKind (S.sameBetaBypassIndex p + 1) =
                        EndpointSidePrefixEventKind.sameBetaOutputSlot ∧
                      S.eventKind (S.sameBetaBypassIndex p + 2) =
                          EndpointSidePrefixEventKind.sameBetaRightSlot ∧
                        cell (S.sameBetaBypassIndex p - 2) ⊆ sideRegion ∧
                          cell (S.sameBetaBypassIndex p + 2) ⊆ sideRegion ∧
                            ∃ s :
                              EuclideanSpace ℝ (Fin 2) ×
                                EuclideanSpace ℝ (Fin 2),
                              ∃ ρ : ℝ,
                                0 < ρ ∧
                                  s ∈ K.segments ∧
                                    p ∈ openSegment ℝ s.1 s.2 ∧
                                      cell (S.sameBetaBypassIndex p - 2) ⊆
                                          Metric.ball p ρ ∧
                                        cell (S.sameBetaBypassIndex p - 1) ⊆
                                            Metric.ball p ρ ∧
                                          cell (S.sameBetaBypassIndex p) ⊆
                                              Metric.ball p ρ ∧
                                            cell (S.sameBetaBypassIndex p + 1) ⊆
                                                Metric.ball p ρ ∧
                                              cell (S.sameBetaBypassIndex p + 2) ⊆
                                                  Metric.ball p ρ ∧
                                                segment ℝ s.1 s.2 ⊆ Rbeta ∧
                                                  Metric.ball p ρ ∩ Rbeta =
                                                    Metric.ball p ρ ∩
                                                      segment ℝ s.1 s.2
  terminal_access_last : S.terminalAccessIndex = S.r
  terminal_access_follows_incoming :
    S.terminalAccessIndex = S.terminalIncomingIndex + 1
  terminal_incoming_index_preterminal :
    S.terminalIncomingIndex < S.r
  terminal_incoming_target_gate :
    targetGate S.terminalIncomingIndex = T.terminalGate Bad
  terminal_incoming_source_mem :
    sourceGate S.terminalIncomingIndex ∈ cell S.terminalIncomingIndex
  terminal_incoming_source_avoid :
    sourceGate S.terminalIncomingIndex ∉
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
        Rbeta ∪ H ∪ Bad)
  terminal_incoming_cell_convex :
    Convex ℝ (cell S.terminalIncomingIndex)
  terminal_incoming_cell_subset_delta :
    cell S.terminalIncomingIndex ⊆ DeltaX
  terminal_incoming_cell_disjoint_Q :
    cell S.terminalIncomingIndex ∩ Qx =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_cell_disjoint_old_bad :
    cell S.terminalIncomingIndex ∩
        ((Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ H) ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_gate_mem_incoming_closure :
    T.terminalGate Bad ∈ closure (cell S.terminalIncomingIndex)
  terminal_gate_not_mem_incoming :
    T.terminalGate Bad ∉ cell S.terminalIncomingIndex
  terminal_incoming_segment_subset :
    segment ℝ (sourceGate S.terminalIncomingIndex) (T.terminalGate Bad) ⊆
      cell S.terminalIncomingIndex ∪
        ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_openSegment_subset :
    openSegment ℝ (sourceGate S.terminalIncomingIndex) (T.terminalGate Bad) ⊆
      cell S.terminalIncomingIndex
  terminal_incoming_segment_meets_terminal_region :
    segment ℝ (sourceGate S.terminalIncomingIndex) (T.terminalGate Bad) ∩
        (T.terminalRegion Bad ∪
          ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))) =
      ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_closure_terminal_meets :
    closure (cell S.terminalIncomingIndex) ∩
        closure (T.terminalRegion Bad) =
      ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_cell_terminal_disjoint :
    cell S.terminalIncomingIndex ∩ T.terminalRegion Bad =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_access_cell :
    cell S.terminalAccessIndex = T.terminalRegion Bad
  terminal_access_source_gate :
    sourceGate S.terminalAccessIndex = T.terminalGate Bad
  preterminal_cell_controls :
    ∀ i : ℕ, i < S.r →
      IsCompact (closure (cell i)) ∧
        closure (cell i) ∩ Qx =
          (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
        sourceGate i ≠ targetGate i ∧
          ∃ a : EuclideanSpace ℝ (Fin 2),
            a ∈ cell i ∧
              ∃ b : EuclideanSpace ℝ (Fin 2),
                b ∈ cell i ∧
                  segment ℝ (sourceGate i) a ⊆
                    cell i ∪
                      ({sourceGate i} :
                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                  segment ℝ b (targetGate i) ⊆
                    cell i ∪
                      ({targetGate i} :
                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                  (∀ x : EuclideanSpace ℝ (Fin 2), x ∈ cell i →
                    ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ cell i →
                      ∃ γ : PolygonalPath,
                        γ.source = x ∧
                          γ.target = y ∧
                            γ.carrier ⊆ cell i)
