import Tablet.EndpointSidePrefixMarkedCellControlsData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixNonBetaCrossingPiecesData]
structure EndpointSidePrefixNonBetaCrossingPiecesData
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
  nonBetaPiece :
    EuclideanSpace ℝ (Fin 2) → PolygonalArc
  nonBetaChargePoint :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  nonbeta_piece_clean :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          (nonBetaPiece p).source = M.sourceGate (M.S.nonBetaEventIndex p) ∧
            (nonBetaPiece p).target = M.targetGate (M.S.nonBetaEventIndex p) ∧
              (nonBetaPiece p).carrier ⊆
                M.markedCell (M.S.nonBetaEventIndex p) ∪
                  ({M.sourceGate (M.S.nonBetaEventIndex p),
                      M.targetGate (M.S.nonBetaEventIndex p)} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                (nonBetaPiece p).relativeInterior ∩ H =
                  ({nonBetaChargePoint p} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                  nonBetaChargePoint p ∈
                    (nonBetaPiece p).relativeInterior ∧
                    nonBetaChargePoint p ∈ H ∧
                      nonBetaChargePoint p ∉ Bad ∧
                        nonBetaChargePoint p ∉
                          (K.points :
                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                          ∃ j : ℕ,
                            ∃ hj : j + 1 < (nonBetaPiece p).vertices.length,
                              nonBetaChargePoint p ∈
                                  openSegment ℝ
                                    (nonBetaPiece p).vertices[j]
                                    (nonBetaPiece p).vertices[j + 1] ∧
                                ∃! s :
                                  EuclideanSpace ℝ (Fin 2) ×
                                    EuclideanSpace ℝ (Fin 2),
                                  s ∈ K.segments ∧
                                    nonBetaChargePoint p ∈
                                      openSegment ℝ s.1 s.2 ∧
                                      ¬ ∃ c : ℝ,
                                        s.2 - s.1 =
                                          c •
                                            ((nonBetaPiece p).vertices[j + 1] -
                                              (nonBetaPiece p).vertices[j])
  nonbeta_charge_injective :
    ∀ p q : EuclideanSpace ℝ (Fin 2),
      p ∈ XA → p ∉ Rbeta →
        q ∈ XA → q ∉ Rbeta →
          nonBetaChargePoint p = nonBetaChargePoint q → p = q
