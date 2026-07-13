import Tablet.EndpointSidePrefixMarkedCellControlsData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTerminalReservedSetData]
structure EndpointSidePrefixTerminalReservedSetData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T)
    (M : EndpointSidePrefixMarkedCellControlsData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) where
-- BODY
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
    ∀ i : ℕ, i < M.S.r →
      M.S.eventRegion i ∪
          ({M.S.eventSource i, M.S.eventTarget i} :
            Set (EuclideanSpace ℝ (Fin 2))) ⊆
        terminalReserved
  final_access_nonconsecutive_event_regions_subset_finalReserved :
    ∀ i : ℕ, i + 1 < M.S.r →
      M.S.eventRegion i ∪
          ({M.S.eventSource i, M.S.eventTarget i} :
            Set (EuclideanSpace ℝ (Fin 2))) ⊆
        finalReserved
