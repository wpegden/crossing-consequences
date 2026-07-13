import Tablet.EndpointSidePrefixMarkedEventCellsData
import Tablet.PolygonalPath

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixMarkedCellControlsData]
structure EndpointSidePrefixMarkedCellControlsData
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
    ∀ i : ℕ, i < S.r → cellAccessPoint i ∈ markedCell i
  cell_exit_mem :
    ∀ i : ℕ, i < S.r → cellExitPoint i ∈ markedCell i
  marked_cell_closure_compact :
    ∀ i : ℕ, i < S.r → IsCompact (closure (markedCell i))
  prefix_marked_cell_closure_disjoint_Q :
    ∀ i : ℕ, i < S.r →
      closure (markedCell i) ∩ Qx =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  initial_index_preterminal : 0 < S.r
  ordinary_index_preterminal :
    ∀ i : ℕ, i ∈ S.ordinarySlotIndices → i < S.r
  nonbeta_index_preterminal :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA → p ∉ Rbeta → S.nonBetaEventIndex p < S.r
  same_beta_block_preterminal :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA → p ∈ Rbeta → S.sameBetaBypassIndex p + 2 < S.r
  terminal_incoming_index_preterminal :
    S.terminalIncomingIndex < S.r
  preterminal_gate_distinct :
    ∀ i : ℕ, i < S.r → sourceGate i ≠ targetGate i
  source_gate_access_segment :
    ∀ i : ℕ, i < S.r →
      segment ℝ (sourceGate i) (cellAccessPoint i) ⊆
        markedCell i ∪
          ({sourceGate i} : Set (EuclideanSpace ℝ (Fin 2)))
  target_gate_access_segment :
    ∀ i : ℕ, i < S.r →
      segment ℝ (cellExitPoint i) (targetGate i) ⊆
        markedCell i ∪
          ({targetGate i} : Set (EuclideanSpace ℝ (Fin 2)))
  cell_polygonal_access :
    ∀ i : ℕ, i < S.r →
      ∀ a : EuclideanSpace ℝ (Fin 2), a ∈ markedCell i →
        ∀ b : EuclideanSpace ℝ (Fin 2), b ∈ markedCell i →
          ∃ γ : PolygonalPath,
            γ.source = a ∧ γ.target = b ∧ γ.carrier ⊆ markedCell i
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
  terminal_incoming_piece_available :
    ∃ C : PolygonalArc,
      C.source = sourceGate S.terminalIncomingIndex ∧
        C.target = T.terminalGate Bad ∧
          C.carrier ⊆
            markedCell S.terminalIncomingIndex ∪
              ({sourceGate S.terminalIncomingIndex, T.terminalGate Bad} :
                Set (EuclideanSpace ℝ (Fin 2))) ∧
            C.relativeInterior ⊆ markedCell S.terminalIncomingIndex
