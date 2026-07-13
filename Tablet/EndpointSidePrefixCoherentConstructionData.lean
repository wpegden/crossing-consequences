import Tablet.EndpointSidePrefixCoherentComponentsData
import Tablet.EndpointSidePrefixConstructiveMarkedEventCellsData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixCoherentConstructionData]
structure EndpointSidePrefixCoherentConstructionData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T)
    (M : EndpointSidePrefixConstructiveMarkedEventCellsData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I)
    extends EndpointSidePrefixCoherentComponentsData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I where
-- BODY
  marked_eq_constructive :
    marked = M.toEndpointSidePrefixMarkedEventCellsData
  terminal_access_piece_is_chosen_step :
    (P.prefixPiece marked.S.r).source = T.terminalGate Bad ∧
      (P.prefixPiece marked.S.r).carrier ⊆
        T.terminalRegion Bad ∪
          ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (P.prefixPiece marked.S.r).relativeInterior ⊆
          T.terminalRegion Bad
  terminal_reserved_sets_are_prepared :
    U.finalReserved = P.preparedFinalReserved ∧
      U.terminalReserved = P.preparedTerminalReserved
  constructive_initial_piece :
    (P.prefixPiece 0).carrier ⊆
      M.markedCell 0 ∪
        ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2)))
  constructive_terminal_incoming_piece :
    (P.prefixPiece marked.S.terminalIncomingIndex).target =
      T.terminalGate Bad
  earlier_prefix_carriers_subset_terminalReserved :
    ∀ i : ℕ, i < marked.S.r →
      (P.prefixPiece i).carrier ⊆ U.terminalReserved
  final_access_nonconsecutive_prefix_subset_finalReserved :
    ∀ i : ℕ, i + 1 < marked.S.r →
      (P.prefixPiece i).carrier ⊆ U.finalReserved
