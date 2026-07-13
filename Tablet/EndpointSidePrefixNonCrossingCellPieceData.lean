import Tablet.EndpointSidePrefixShrunkMarkedCellData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixNonCrossingCellPieceData]
structure EndpointSidePrefixNonCrossingCellPieceData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T)
    (M : EndpointSidePrefixShrunkMarkedCellData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) where
-- BODY
  initial_piece_available :
    ∃ C : PolygonalArc,
      C.source = Aarc.source ∧
        C.target = M.targetGate 0 ∧
          C.carrier ⊆
            M.markedCell 0 ∪
              ({Aarc.source, M.targetGate 0} :
                Set (EuclideanSpace ℝ (Fin 2))) ∧
            C.relativeInterior ⊆ M.markedCell 0
  ordinary_piece_available :
    ∀ i : ℕ, i ∈ M.S.ordinarySlotIndices →
      ∃ C : PolygonalArc,
        C.source = M.sourceGate i ∧
          C.target = M.targetGate i ∧
            C.carrier ⊆
              M.markedCell i ∪
                ({M.sourceGate i, M.targetGate i} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
              C.relativeInterior ∩ H =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                C.relativeInterior ∩
                    (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
                      Rbeta ∪ Bad) =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_incoming_piece_available :
    ∃ C : PolygonalArc,
      C.source = M.sourceGate M.S.terminalIncomingIndex ∧
        C.target = T.terminalGate Bad ∧
          C.carrier ⊆
            M.markedCell M.S.terminalIncomingIndex ∪
              ({M.sourceGate M.S.terminalIncomingIndex, T.terminalGate Bad} :
                Set (EuclideanSpace ℝ (Fin 2))) ∧
            C.relativeInterior ⊆ M.markedCell M.S.terminalIncomingIndex
