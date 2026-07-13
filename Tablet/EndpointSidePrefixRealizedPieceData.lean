import Tablet.EndpointSidePrefixSameBetaBlockData
import Tablet.EndpointSidePrefixTraversalScheduleData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixRealizedPieceData]
structure EndpointSidePrefixRealizedPieceData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (S : EndpointSidePrefixTraversalScheduleData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T) where
-- BODY
  prefixPiece : ℕ → PolygonalArc
  xPrefix : Finset (EuclideanSpace ℝ (Fin 2))
  chargePrefix :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  sameBetaBypassSource :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  sameBetaBypassTarget :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  sameBetaBypassOpen :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))
  sameBetaBypassComponent :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))
  event_piece_source :
    ∀ i : ℕ, i ≤ S.r → S.eventSource i = (prefixPiece i).source
  event_piece_target :
    ∀ i : ℕ, i ≤ S.r → S.eventTarget i = (prefixPiece i).target
  event_piece_carrier_subset :
    ∀ i : ℕ, i ≤ S.r →
      (prefixPiece i).carrier ⊆
        S.eventRegion i ∪
          ({S.eventSource i, S.eventTarget i} :
            Set (EuclideanSpace ℝ (Fin 2)))
  ordinary_slot_relativeInterior_avoids_H :
    ∀ i : ℕ, i ∈ S.ordinarySlotIndices →
      (prefixPiece i).relativeInterior ∩ H =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  nonbeta_connector_spec :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          ∃ z : EuclideanSpace ℝ (Fin 2),
            z ∈ xPrefix ∧
              chargePrefix z = p ∧
                z ∈
                  (prefixPiece (S.nonBetaEventIndex p)).relativeInterior ∧
                  z ∈ H
  same_beta_block_data :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          EndpointSidePrefixSameBetaBlockData
            Aarc Barc BplusArc Rbeta H Bad p
            (prefixPiece (S.sameBetaEventIndex p - 2))
            (prefixPiece (S.sameBetaEventIndex p - 1))
            (prefixPiece (S.sameBetaEventIndex p))
            (prefixPiece (S.sameBetaEventIndex p + 1))
            (prefixPiece (S.sameBetaEventIndex p + 2))
  terminal_incoming_target :
    (prefixPiece S.terminalIncomingIndex).target = T.terminalGate Bad
  initial_piece_source :
    (prefixPiece 0).source = Aarc.source
  initial_piece_carrier_subset :
    (prefixPiece 0).carrier ⊆
      StartSector ∪
        ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2)))
  initial_piece_relativeInterior_subset :
    (prefixPiece 0).relativeInterior ⊆ StartSector
  prefix_source : (prefixPiece 0).source = Aarc.source
  prefix_consecutive_sources :
    ∀ i : ℕ, i < S.r →
      (prefixPiece i).target = (prefixPiece (i + 1)).source
  prefix_consecutive_meets :
    ∀ i : ℕ, i < S.r →
      (prefixPiece i).carrier ∩ (prefixPiece (i + 1)).carrier =
        ({(prefixPiece i).target} : Set (EuclideanSpace ℝ (Fin 2)))
  prefix_nonconsecutive_disjoint :
    ∀ i j : ℕ, i ≤ S.r → j ≤ S.r → i + 1 < j →
      Disjoint (prefixPiece i).carrier (prefixPiece j).carrier
  prefix_internal_gates_avoid :
    ∀ i : ℕ, i < S.r →
      (prefixPiece i).target ∉
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad)
  prefix_relative_interiors_avoid :
    ∀ i : ℕ, i ≤ S.r →
      (prefixPiece i).relativeInterior ∩
          (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ Bad) =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  xPrefix_spec :
    ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ xPrefix ↔
        (∃ i : ℕ, i ≤ S.r ∧ z ∈ (prefixPiece i).relativeInterior) ∧
          z ∈ H
  chargePrefix_mem :
    ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ xPrefix → chargePrefix z ∈ XA ∧ chargePrefix z ∉ Rbeta
  chargePrefix_injective :
    ∀ z w : EuclideanSpace ℝ (Fin 2),
      z ∈ xPrefix → w ∈ xPrefix →
        chargePrefix z = chargePrefix w → z = w
  xPrefix_clean :
    ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ xPrefix →
        z ∉ Bad ∧
          z ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2))) ∧
            ∃ i : ℕ,
              i ≤ S.r ∧
                ∃ j : ℕ,
                  ∃ hj : j + 1 < (prefixPiece i).vertices.length,
                    z ∈
                        openSegment ℝ
                          (prefixPiece i).vertices[j]
                          (prefixPiece i).vertices[j + 1] ∧
                      ∃! s :
                        EuclideanSpace ℝ (Fin 2) ×
                          EuclideanSpace ℝ (Fin 2),
                        s ∈ K.segments ∧
                          z ∈ openSegment ℝ s.1 s.2 ∧
                            ¬ ∃ c : ℝ,
                              s.2 - s.1 =
                                c •
                                  ((prefixPiece i).vertices[j + 1] -
                                    (prefixPiece i).vertices[j])
  same_beta_bypass :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          ∃ i : ℕ,
            i ≤ S.r ∧
              (prefixPiece i).relativeInterior ∩ H =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                (prefixPiece i).relativeInterior ∩ Rbeta =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  same_beta_bypass_attached :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          0 < S.sameBetaBypassIndex p ∧
            S.sameBetaBypassIndex p < S.r ∧
              (prefixPiece (S.sameBetaBypassIndex p)).source =
                sameBetaBypassSource p ∧
                (prefixPiece (S.sameBetaBypassIndex p)).target =
                  sameBetaBypassTarget p ∧
                  (prefixPiece (S.sameBetaBypassIndex p)).carrier ⊆
                    sameBetaBypassOpen p ∧
                    IsOpen (sameBetaBypassOpen p) ∧
                      ComplementComponent
                        (sameBetaBypassOpen p)ᶜ
                        (sameBetaBypassComponent p) ∧
                        sameBetaBypassSource p ∈
                          sameBetaBypassComponent p ∧
                          sameBetaBypassTarget p ∈
                            sameBetaBypassComponent p ∧
                            sameBetaBypassOpen p ∩
                                (Aarc.carrier ∪ Barc.carrier ∪
                                  BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                              (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  same_beta_bypass_neighbor_joints :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          (prefixPiece (S.sameBetaBypassIndex p - 1)).target =
            sameBetaBypassSource p ∧
            (prefixPiece (S.sameBetaBypassIndex p + 1)).source =
              sameBetaBypassTarget p ∧
              (prefixPiece (S.sameBetaBypassIndex p - 1)).carrier ∩
                  (prefixPiece (S.sameBetaBypassIndex p)).carrier =
                ({sameBetaBypassSource p} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
                (prefixPiece (S.sameBetaBypassIndex p)).carrier ∩
                    (prefixPiece (S.sameBetaBypassIndex p + 1)).carrier =
                  ({sameBetaBypassTarget p} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                  Disjoint
                    (prefixPiece (S.sameBetaBypassIndex p - 1)).carrier
                    (prefixPiece (S.sameBetaBypassIndex p + 1)).carrier
  same_beta_bypass_outer_splices :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          1 < S.sameBetaBypassIndex p ∧
            S.sameBetaBypassIndex p + 1 < S.r ∧
              (prefixPiece (S.sameBetaBypassIndex p - 2)).target =
                (prefixPiece (S.sameBetaBypassIndex p - 1)).source ∧
                (prefixPiece (S.sameBetaBypassIndex p + 1)).target =
                  (prefixPiece (S.sameBetaBypassIndex p + 2)).source ∧
                  (prefixPiece (S.sameBetaBypassIndex p - 2)).carrier ∩
                      (prefixPiece (S.sameBetaBypassIndex p - 1)).carrier =
                    ({(prefixPiece (S.sameBetaBypassIndex p - 2)).target} :
                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                    (prefixPiece (S.sameBetaBypassIndex p + 1)).carrier ∩
                        (prefixPiece (S.sameBetaBypassIndex p + 2)).carrier =
                      ({(prefixPiece (S.sameBetaBypassIndex p + 1)).target} :
                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                      Disjoint
                        (prefixPiece (S.sameBetaBypassIndex p - 2)).carrier
                        (prefixPiece (S.sameBetaBypassIndex p)).carrier ∧
                        Disjoint
                          (prefixPiece (S.sameBetaBypassIndex p - 2)).carrier
                          (prefixPiece (S.sameBetaBypassIndex p + 1)).carrier ∧
                          Disjoint
                            (prefixPiece (S.sameBetaBypassIndex p - 2)).carrier
                            (prefixPiece (S.sameBetaBypassIndex p + 2)).carrier ∧
                            Disjoint
                              (prefixPiece (S.sameBetaBypassIndex p - 1)).carrier
                              (prefixPiece (S.sameBetaBypassIndex p + 2)).carrier ∧
                              Disjoint
                                (prefixPiece (S.sameBetaBypassIndex p)).carrier
                                (prefixPiece (S.sameBetaBypassIndex p + 2)).carrier ∧
                                (prefixPiece (S.sameBetaBypassIndex p - 2)).target ∉
                                  (Aarc.carrier ∪ Barc.carrier ∪
                                    BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) ∧
                                  (prefixPiece (S.sameBetaBypassIndex p + 1)).target ∉
                                    (Aarc.carrier ∪ Barc.carrier ∪
                                      BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) ∧
                                    (prefixPiece (S.sameBetaBypassIndex p - 2)).relativeInterior ∩
                                        (Aarc.carrier ∪ Barc.carrier ∪
                                          BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                                      (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                      (prefixPiece (S.sameBetaBypassIndex p - 1)).relativeInterior ∩
                                          (Aarc.carrier ∪ Barc.carrier ∪
                                            BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                                        (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                        (prefixPiece (S.sameBetaBypassIndex p + 1)).relativeInterior ∩
                                            (Aarc.carrier ∪ Barc.carrier ∪
                                              BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                                          (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                          (prefixPiece (S.sameBetaBypassIndex p + 2)).relativeInterior ∩
                                              (Aarc.carrier ∪ Barc.carrier ∪
                                                BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                                            (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  preparedFinalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  preparedTerminalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  preparedFinalReserved_compact : IsCompact preparedFinalReserved
  preparedTerminalReserved_compact : IsCompact preparedTerminalReserved
  prepared_terminal_region_final_reserved_disjoint :
    (T.terminalRegion Bad ∪
        ({T.terminalGate Bad} :
          Set (EuclideanSpace ℝ (Fin 2)))) ∩
        ((Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ H) ∪ Bad ∪ preparedFinalReserved) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  prepared_terminal_region_terminal_reserved_meets :
    (T.terminalRegion Bad ∪
        ({T.terminalGate Bad} :
          Set (EuclideanSpace ℝ (Fin 2)))) ∩ preparedTerminalReserved =
      ({T.terminalGate Bad} : Set (EuclideanSpace ℝ (Fin 2)))
  prepared_terminal_reserved_disjoint_Q :
    Qx ∩ preparedTerminalReserved =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
