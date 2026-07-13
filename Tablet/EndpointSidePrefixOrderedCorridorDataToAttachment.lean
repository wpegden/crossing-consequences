import Tablet.EndpointSidePrefixAttachment
import Tablet.EndpointSidePrefixOrderedCorridorData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixOrderedCorridorDataToAttachment]
lemma EndpointSidePrefixOrderedCorridorDataToAttachment
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (C : EndpointSidePrefixOrderedCorridorData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T) :
    ∃ E :
      EndpointSidePrefixAttachment
        Aarc Barc BplusArc Rbeta H Bad DeltaX Qx K XA,
      (E.prefixPiece 0).source = Aarc.source ∧
        (E.prefixPiece 0).carrier ⊆
          StartSector ∪
            ({Aarc.source} :
              Set (EuclideanSpace ℝ (Fin 2))) ∧
          (E.prefixPiece 0).relativeInterior ⊆ StartSector := by
-- BODY
  refine
    ⟨{ r := C.r
       prefixPiece := C.prefixPiece
       xPrefix := C.xPrefix
       chargePrefix := C.chargePrefix
       omega := C.omega
       terminalSide := C.terminalSide
       terminalConnector := C.terminalConnector
       prefix_source := C.prefix_source
       prefix_target := C.prefix_target
       prefix_consecutive_sources := C.prefix_consecutive_sources
       prefix_consecutive_meets := C.prefix_consecutive_meets
       prefix_nonconsecutive_disjoint := C.prefix_nonconsecutive_disjoint
       prefix_internal_gates_avoid := C.prefix_internal_gates_avoid
       prefix_relative_interiors_avoid := C.prefix_relative_interiors_avoid
       xPrefix_spec := C.xPrefix_spec
       chargePrefix_mem := C.chargePrefix_mem
       chargePrefix_injective := C.chargePrefix_injective
       xPrefix_clean := C.xPrefix_clean
       same_beta_bypass := C.same_beta_bypass
       sameBetaBypassIndex := C.sameBetaBypassIndex
       sameBetaBypassSource := C.sameBetaBypassSource
       sameBetaBypassTarget := C.sameBetaBypassTarget
       sameBetaBypassOpen := C.sameBetaBypassOpen
       sameBetaBypassComponent := C.sameBetaBypassComponent
       same_beta_bypass_attached := C.same_beta_bypass_attached
       same_beta_bypass_neighbor_joints := C.same_beta_bypass_neighbor_joints
       same_beta_bypass_outer_splices := C.same_beta_bypass_outer_splices
       terminal_source_mem_delta := C.terminal_source_mem_delta
       terminal_source_not_mem_Q := C.terminal_source_not_mem_Q
       terminal_source_avoid := C.terminal_source_avoid
       terminal_side_target := C.terminal_side_target
       terminal_connector_source := C.terminal_connector_source
       terminal_connector_target := C.terminal_connector_target
       omega_mem_Q := C.omega_mem_Q
       omega_ne_target := C.omega_ne_target
       omega_avoid := C.omega_avoid
       terminal_side_subset_delta := C.terminal_side_subset_delta
       terminal_side_meets_Q := C.terminal_side_meets_Q
       terminal_side_relativeInterior_avoid :=
        C.terminal_side_relativeInterior_avoid
       terminal_connector_subset_Q := C.terminal_connector_subset_Q
       terminal_connector_relativeInterior_avoid :=
        C.terminal_connector_relativeInterior_avoid
       predecessor_meets_terminal := C.predecessor_meets_terminal
       earlier_prefix_disjoint_terminal := C.earlier_prefix_disjoint_terminal
       prefix_disjoint_terminal_connector :=
        C.prefix_disjoint_terminal_connector },
      ?_, ?_, ?_⟩
  · exact C.initial_piece_source
  · exact C.initial_piece_carrier_subset
  · exact C.initial_piece_relativeInterior_subset
