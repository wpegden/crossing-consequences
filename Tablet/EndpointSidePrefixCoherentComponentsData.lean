import Tablet.EndpointSidePrefixMarkedEventCellsData
import Tablet.EndpointSidePrefixRealizedPieceData
import Tablet.EndpointSidePrefixTerminalAssemblyData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixCoherentComponentsData]
structure EndpointSidePrefixCoherentComponentsData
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
  marked : EndpointSidePrefixMarkedEventCellsData
    Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I
  P : EndpointSidePrefixRealizedPieceData
    Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T marked.S
  U : EndpointSidePrefixTerminalAssemblyData
    Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T marked.S P
  finalReserved_eq_prepared :
    U.finalReserved = P.preparedFinalReserved
  terminalReserved_eq_prepared :
    U.terminalReserved = P.preparedTerminalReserved
  terminal_access_piece_scheduled :
    marked.S.terminalAccessIndex = marked.S.r ∧
      marked.S.terminalAccessIndex = marked.S.terminalIncomingIndex + 1
  terminal_access_piece_source :
    (P.prefixPiece marked.S.r).source = T.terminalGate Bad
  terminal_access_piece_target :
    (P.prefixPiece marked.S.r).target = U.terminalSide.source
  terminal_access_piece_carrier_subset :
    (P.prefixPiece marked.S.r).carrier ⊆
      T.terminalRegion Bad ∪
        ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_access_piece_relativeInterior_subset :
    (P.prefixPiece marked.S.r).relativeInterior ⊆ T.terminalRegion Bad
  terminal_access_piece_finalReserved_disjoint :
    Disjoint (P.prefixPiece marked.S.r).carrier U.finalReserved
  terminal_access_piece_terminalReserved_meets :
    (P.prefixPiece marked.S.r).carrier ∩ U.terminalReserved =
      ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_access_piece_relativeInterior_avoid :
    (P.prefixPiece marked.S.r).relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_access_piece_meets_terminal :
    (P.prefixPiece marked.S.r).carrier ∩ U.terminalSide.carrier =
      ({U.terminalSide.source} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_access_piece_disjoint_connector :
    Disjoint (P.prefixPiece marked.S.r).carrier U.terminalConnector.carrier
  initial_piece_realizes_marked_cell :
    (P.prefixPiece 0).carrier ⊆
      marked.markedCell 0 ∪
        ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2)))
  ordinary_piece_realizes_marked_cell :
    ∀ i : ℕ, i ∈ marked.S.ordinarySlotIndices →
      (P.prefixPiece i).carrier ⊆
          marked.markedCell i ∪
            ({marked.sourceGate i, marked.targetGate i} :
              Set (EuclideanSpace ℝ (Fin 2))) ∧
        (P.prefixPiece i).relativeInterior ∩ H =
          (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  nonbeta_piece_realizes_marked_cell :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          (P.prefixPiece (marked.S.nonBetaEventIndex p)).carrier ⊆
              marked.markedCell (marked.S.nonBetaEventIndex p) ∪
                ({marked.sourceGate (marked.S.nonBetaEventIndex p),
                    marked.targetGate (marked.S.nonBetaEventIndex p)} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
            ∃ z : EuclideanSpace ℝ (Fin 2),
              z ∈ P.xPrefix ∧
                P.chargePrefix z = p ∧
                  z ∈
                    (P.prefixPiece
                      (marked.S.nonBetaEventIndex p)).relativeInterior ∧
                    z ∈ H
  same_beta_block_realizes_marked_cells :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          Nonempty
            (EndpointSidePrefixSameBetaBlockData
              Aarc Barc BplusArc Rbeta H Bad p
              (P.prefixPiece (marked.S.sameBetaBypassIndex p - 2))
              (P.prefixPiece (marked.S.sameBetaBypassIndex p - 1))
              (P.prefixPiece (marked.S.sameBetaBypassIndex p))
              (P.prefixPiece (marked.S.sameBetaBypassIndex p + 1))
              (P.prefixPiece (marked.S.sameBetaBypassIndex p + 2))) ∧
            (P.prefixPiece (marked.S.sameBetaBypassIndex p - 2)).carrier ⊆
              marked.markedCell (marked.S.sameBetaBypassIndex p - 2) ∪
                ({marked.sourceGate (marked.S.sameBetaBypassIndex p - 2),
                    marked.targetGate (marked.S.sameBetaBypassIndex p - 2)} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
            (P.prefixPiece (marked.S.sameBetaBypassIndex p - 1)).carrier ⊆
              marked.markedCell (marked.S.sameBetaBypassIndex p - 1) ∪
                ({marked.sourceGate (marked.S.sameBetaBypassIndex p - 1),
                    marked.targetGate (marked.S.sameBetaBypassIndex p - 1)} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
            (P.prefixPiece (marked.S.sameBetaBypassIndex p)).carrier ⊆
              marked.markedCell (marked.S.sameBetaBypassIndex p) ∪
                ({marked.sourceGate (marked.S.sameBetaBypassIndex p),
                    marked.targetGate (marked.S.sameBetaBypassIndex p)} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
            (P.prefixPiece (marked.S.sameBetaBypassIndex p + 1)).carrier ⊆
              marked.markedCell (marked.S.sameBetaBypassIndex p + 1) ∪
                ({marked.sourceGate (marked.S.sameBetaBypassIndex p + 1),
                    marked.targetGate (marked.S.sameBetaBypassIndex p + 1)} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
            (P.prefixPiece (marked.S.sameBetaBypassIndex p + 2)).carrier ⊆
              marked.markedCell (marked.S.sameBetaBypassIndex p + 2) ∪
                ({marked.sourceGate (marked.S.sameBetaBypassIndex p + 2),
                    marked.targetGate (marked.S.sameBetaBypassIndex p + 2)} :
                  Set (EuclideanSpace ℝ (Fin 2)))
