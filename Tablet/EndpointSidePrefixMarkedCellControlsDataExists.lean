import Tablet.EndpointSidePrefixMarkedCellControlsData
import Tablet.EndpointSidePrefixNonCrossingCellPieceData
import Tablet.EndpointSidePrefixNonCrossingCellPieceDataExists
import Tablet.EndpointSidePrefixShrunkMarkedCellData
import Tablet.EndpointSidePrefixShrunkMarkedCellDataExists

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixMarkedCellControlsDataExists]
lemma EndpointSidePrefixMarkedCellControlsDataExists
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T) :
    Nonempty
      (EndpointSidePrefixMarkedCellControlsData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) := by
-- BODY
  rcases EndpointSidePrefixShrunkMarkedCellDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I with ⟨M⟩
  rcases EndpointSidePrefixNonCrossingCellPieceDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I M with ⟨P⟩
  exact
    ⟨{
      toEndpointSidePrefixMarkedEventCellsData :=
        M.toEndpointSidePrefixMarkedEventCellsData
      cellAccessPoint := M.cellAccessPoint
      cellExitPoint := M.cellExitPoint
      cell_access_mem := M.cell_access_mem
      cell_exit_mem := M.cell_exit_mem
      marked_cell_closure_compact := M.marked_cell_closure_compact
      prefix_marked_cell_closure_disjoint_Q :=
        M.prefix_marked_cell_closure_disjoint_Q
      initial_index_preterminal := M.initial_index_preterminal
      ordinary_index_preterminal := M.ordinary_index_preterminal
      nonbeta_index_preterminal := M.nonbeta_index_preterminal
      same_beta_block_preterminal := M.same_beta_block_preterminal
      terminal_incoming_index_preterminal :=
        M.terminal_incoming_index_preterminal
      preterminal_gate_distinct := M.preterminal_gate_distinct
      source_gate_access_segment := M.source_gate_access_segment
      target_gate_access_segment := M.target_gate_access_segment
      cell_polygonal_access := M.cell_polygonal_access
      initial_piece_available := P.initial_piece_available
      ordinary_piece_available := P.ordinary_piece_available
      terminal_incoming_piece_available :=
        P.terminal_incoming_piece_available
    }⟩
