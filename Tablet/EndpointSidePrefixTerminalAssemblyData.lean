import Tablet.EndpointSidePrefixRealizedPieceData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTerminalAssemblyData]
structure EndpointSidePrefixTerminalAssemblyData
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
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T S) where
-- BODY
  omega : EuclideanSpace ℝ (Fin 2)
  terminalSide : PolygonalArc
  terminalConnector : PolygonalArc
  finalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  terminalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  prefix_target : (P.prefixPiece S.r).target = terminalSide.source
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
  terminal_source_mem_delta : terminalSide.source ∈ DeltaX
  terminal_source_not_mem_Q : terminalSide.source ∉ Qx
  terminal_source_avoid :
    terminalSide.source ∉
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
        Rbeta ∪ H ∪ Bad)
  terminal_side_target : terminalSide.target = omega
  terminal_connector_source : terminalConnector.source = omega
  terminal_connector_target : terminalConnector.target = BplusArc.target
  omega_mem_Q : omega ∈ Qx
  omega_ne_target : omega ≠ BplusArc.target
  omega_avoid :
    omega ∉
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
        Rbeta ∪ H ∪ Bad)
  terminal_side_subset_delta : terminalSide.carrier ⊆ DeltaX
  terminal_side_meets_Q :
    terminalSide.carrier ∩ Qx =
      ({omega} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_side_relativeInterior_avoid :
    terminalSide.relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_connector_subset_Q : terminalConnector.carrier ⊆ Qx
  terminal_connector_relativeInterior_avoid :
    terminalConnector.relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  predecessor_meets_terminal :
    (P.prefixPiece S.r).carrier ∩ terminalSide.carrier =
      ({terminalSide.source} : Set (EuclideanSpace ℝ (Fin 2)))
  earlier_prefix_disjoint_terminal :
    ∀ i : ℕ, i < S.r →
      Disjoint (P.prefixPiece i).carrier terminalSide.carrier
  prefix_disjoint_terminal_connector :
    ∀ i : ℕ, i ≤ S.r →
      Disjoint (P.prefixPiece i).carrier terminalConnector.carrier
