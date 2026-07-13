import Tablet.EndpointSidePrefixMarkedCellControlsData
import Tablet.EndpointSidePrefixSameBetaBlockData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixSameBetaBlockPiecesData]
structure EndpointSidePrefixSameBetaBlockPiecesData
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
  same_beta_block_piece_available :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          ∃ C0 C1 C2 C3 C4 : PolygonalArc,
            Nonempty
              (EndpointSidePrefixSameBetaBlockData
                Aarc Barc BplusArc Rbeta H Bad p C0 C1 C2 C3 C4) ∧
              C0.carrier ⊆
                M.markedCell (M.S.sameBetaBypassIndex p - 2) ∪
                  ({M.sourceGate (M.S.sameBetaBypassIndex p - 2),
                      M.targetGate (M.S.sameBetaBypassIndex p - 2)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C1.carrier ⊆
                M.markedCell (M.S.sameBetaBypassIndex p - 1) ∪
                  ({M.sourceGate (M.S.sameBetaBypassIndex p - 1),
                      M.targetGate (M.S.sameBetaBypassIndex p - 1)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C2.carrier ⊆
                M.markedCell (M.S.sameBetaBypassIndex p) ∪
                  ({M.sourceGate (M.S.sameBetaBypassIndex p),
                      M.targetGate (M.S.sameBetaBypassIndex p)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C3.carrier ⊆
                M.markedCell (M.S.sameBetaBypassIndex p + 1) ∪
                  ({M.sourceGate (M.S.sameBetaBypassIndex p + 1),
                      M.targetGate (M.S.sameBetaBypassIndex p + 1)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C4.carrier ⊆
                M.markedCell (M.S.sameBetaBypassIndex p + 2) ∪
                  ({M.sourceGate (M.S.sameBetaBypassIndex p + 2),
                      M.targetGate (M.S.sameBetaBypassIndex p + 2)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
              C0.source = M.sourceGate (M.S.sameBetaBypassIndex p - 2) ∧
              C0.target = M.targetGate (M.S.sameBetaBypassIndex p - 2) ∧
              C1.source = M.sourceGate (M.S.sameBetaBypassIndex p - 1) ∧
              C1.target = M.targetGate (M.S.sameBetaBypassIndex p - 1) ∧
              C2.source = M.sourceGate (M.S.sameBetaBypassIndex p) ∧
              C2.target = M.targetGate (M.S.sameBetaBypassIndex p) ∧
              C3.source = M.sourceGate (M.S.sameBetaBypassIndex p + 1) ∧
              C3.target = M.targetGate (M.S.sameBetaBypassIndex p + 1) ∧
              C4.source = M.sourceGate (M.S.sameBetaBypassIndex p + 2) ∧
              C4.target = M.targetGate (M.S.sameBetaBypassIndex p + 2)
