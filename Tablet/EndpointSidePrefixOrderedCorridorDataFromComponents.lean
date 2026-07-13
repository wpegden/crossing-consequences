import Tablet.EndpointSidePrefixOrderedCorridorData
import Tablet.EndpointSidePrefixTerminalAssemblyData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixOrderedCorridorDataFromComponents]
lemma EndpointSidePrefixOrderedCorridorDataFromComponents
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (S : EndpointSidePrefixTraversalScheduleData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T)
    (P : EndpointSidePrefixRealizedPieceData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T S)
    (U : EndpointSidePrefixTerminalAssemblyData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T S P) :
    Nonempty
      (EndpointSidePrefixOrderedCorridorData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T) := by
-- BODY
  exact
    ⟨{
      r := S.r
      prefixPiece := P.prefixPiece
      xPrefix := P.xPrefix
      chargePrefix := P.chargePrefix
      omega := U.omega
      terminalSide := U.terminalSide
      terminalConnector := U.terminalConnector
      eventCount := S.eventCount
      eventKind := S.eventKind
      eventSource := S.eventSource
      eventTarget := S.eventTarget
      eventRegion := S.eventRegion
      ordinarySlotIndices := S.ordinarySlotIndices
      nonBetaEventIndex := S.nonBetaEventIndex
      sameBetaEventIndex := S.sameBetaEventIndex
      sameBetaBypassIndex := S.sameBetaBypassIndex
      sameBetaBypassSource := P.sameBetaBypassSource
      sameBetaBypassTarget := P.sameBetaBypassTarget
      sameBetaBypassOpen := P.sameBetaBypassOpen
      sameBetaBypassComponent := P.sameBetaBypassComponent
      terminalIncomingIndex := S.terminalIncomingIndex
      terminalAccessIndex := S.terminalAccessIndex
      finalReserved := U.finalReserved
      terminalReserved := U.terminalReserved
      eventCount_pos := S.eventCount_pos
      prefix_indices_are_events := S.prefix_indices_are_events
      first_event_initial := S.first_event_initial
      terminal_incoming_kind := S.terminal_incoming_kind
      terminal_access_kind := S.terminal_access_kind
      terminal_access_region := S.terminal_access_region
      terminal_access_source := S.terminal_access_source
      event_region_open := S.event_region_open
      event_piece_source := P.event_piece_source
      event_piece_target := P.event_piece_target
      event_piece_carrier_subset := P.event_piece_carrier_subset
      event_nonconsecutive_regions_disjoint :=
        S.event_nonconsecutive_regions_disjoint
      ordinary_slot_indices_bound := S.ordinary_slot_indices_bound
      ordinary_slot_kind := S.ordinary_slot_kind
      ordinary_slot_relativeInterior_avoids_H :=
        P.ordinary_slot_relativeInterior_avoids_H
      nonbeta_connector_spec := by
        intro p hp hpR
        exact And.intro (S.nonbeta_event_kind p hp hpR).1
          (And.intro (S.nonbeta_event_kind p hp hpR).2
            (P.nonbeta_connector_spec p hp hpR))
      same_beta_event_middle := S.same_beta_event_middle
      same_beta_block_data := P.same_beta_block_data
      terminal_incoming_bound := S.terminal_incoming_bound
      terminal_incoming_target := P.terminal_incoming_target
      terminal_incoming_region_disjoint_Q :=
        S.terminal_incoming_region_disjoint_Q
      finalReserved_compact := U.finalReserved_compact
      terminalReserved_compact := U.terminalReserved_compact
      terminal_region_final_reserved_disjoint :=
        U.terminal_region_final_reserved_disjoint
      terminal_region_terminal_reserved_meets :=
        U.terminal_region_terminal_reserved_meets
      terminal_reserved_disjoint_Q := U.terminal_reserved_disjoint_Q
      initial_piece_source := P.initial_piece_source
      initial_piece_carrier_subset := P.initial_piece_carrier_subset
      initial_piece_relativeInterior_subset :=
        P.initial_piece_relativeInterior_subset
      prefix_source := P.prefix_source
      prefix_target := U.prefix_target
      prefix_consecutive_sources := P.prefix_consecutive_sources
      prefix_consecutive_meets := P.prefix_consecutive_meets
      prefix_nonconsecutive_disjoint := P.prefix_nonconsecutive_disjoint
      prefix_internal_gates_avoid := P.prefix_internal_gates_avoid
      prefix_relative_interiors_avoid := P.prefix_relative_interiors_avoid
      xPrefix_spec := P.xPrefix_spec
      chargePrefix_mem := P.chargePrefix_mem
      chargePrefix_injective := P.chargePrefix_injective
      xPrefix_clean := P.xPrefix_clean
      same_beta_bypass := P.same_beta_bypass
      same_beta_bypass_attached := P.same_beta_bypass_attached
      same_beta_bypass_neighbor_joints :=
        P.same_beta_bypass_neighbor_joints
      same_beta_bypass_outer_splices := P.same_beta_bypass_outer_splices
      terminal_source_mem_delta := U.terminal_source_mem_delta
      terminal_source_not_mem_Q := U.terminal_source_not_mem_Q
      terminal_source_avoid := U.terminal_source_avoid
      terminal_side_target := U.terminal_side_target
      terminal_connector_source := U.terminal_connector_source
      terminal_connector_target := U.terminal_connector_target
      omega_mem_Q := U.omega_mem_Q
      omega_ne_target := U.omega_ne_target
      omega_avoid := U.omega_avoid
      terminal_side_subset_delta := U.terminal_side_subset_delta
      terminal_side_meets_Q := U.terminal_side_meets_Q
      terminal_side_relativeInterior_avoid :=
        U.terminal_side_relativeInterior_avoid
      terminal_connector_subset_Q := U.terminal_connector_subset_Q
      terminal_connector_relativeInterior_avoid :=
        U.terminal_connector_relativeInterior_avoid
      predecessor_meets_terminal := U.predecessor_meets_terminal
      earlier_prefix_disjoint_terminal :=
        U.earlier_prefix_disjoint_terminal
      prefix_disjoint_terminal_connector :=
        U.prefix_disjoint_terminal_connector
    }⟩
