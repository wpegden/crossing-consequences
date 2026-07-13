import Tablet.EndpointSidePrefixAttachment
import Tablet.EndpointSidePrefixEventKind
import Tablet.EndpointSidePrefixSameBetaBlockData
import Tablet.FinitePolygonalSet
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixOrderedCorridorData]
structure EndpointSidePrefixOrderedCorridorData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target) where
-- BODY
  r : ℕ
  prefixPiece : ℕ → PolygonalArc
  xPrefix : Finset (EuclideanSpace ℝ (Fin 2))
  chargePrefix :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  omega : EuclideanSpace ℝ (Fin 2)
  terminalSide : PolygonalArc
  terminalConnector : PolygonalArc
  eventCount : ℕ
  eventKind : ℕ → EndpointSidePrefixEventKind
  eventSource :
    ℕ → EuclideanSpace ℝ (Fin 2)
  eventTarget :
    ℕ → EuclideanSpace ℝ (Fin 2)
  eventRegion :
    ℕ → Set (EuclideanSpace ℝ (Fin 2))
  ordinarySlotIndices : Finset ℕ
  nonBetaEventIndex :
    EuclideanSpace ℝ (Fin 2) → ℕ
  sameBetaEventIndex :
    EuclideanSpace ℝ (Fin 2) → ℕ
  sameBetaBypassIndex : EuclideanSpace ℝ (Fin 2) → ℕ
  sameBetaBypassSource :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  sameBetaBypassTarget :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  sameBetaBypassOpen :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))
  sameBetaBypassComponent :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2))
  terminalIncomingIndex : ℕ
  terminalAccessIndex : ℕ
  finalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  terminalReserved :
    Set (EuclideanSpace ℝ (Fin 2))
  eventCount_pos : 0 < eventCount
  prefix_indices_are_events :
    ∀ i : ℕ, i ≤ r → i < eventCount
  first_event_initial :
    eventKind 0 = EndpointSidePrefixEventKind.initialSector
  terminal_incoming_kind :
    eventKind terminalIncomingIndex =
      EndpointSidePrefixEventKind.terminalIncomingSlot
  terminal_access_kind :
    eventKind terminalAccessIndex =
      EndpointSidePrefixEventKind.terminalAccessStep
  terminal_access_region :
    eventRegion terminalAccessIndex = T.terminalRegion Bad
  terminal_access_source :
    eventSource terminalAccessIndex = T.terminalGate Bad
  event_region_open :
    ∀ i : ℕ, i < eventCount → IsOpen (eventRegion i)
  event_piece_source :
    ∀ i : ℕ, i ≤ r → eventSource i = (prefixPiece i).source
  event_piece_target :
    ∀ i : ℕ, i ≤ r → eventTarget i = (prefixPiece i).target
  event_piece_carrier_subset :
    ∀ i : ℕ, i ≤ r →
      (prefixPiece i).carrier ⊆
        eventRegion i ∪
          ({eventSource i, eventTarget i} :
            Set (EuclideanSpace ℝ (Fin 2)))
  event_nonconsecutive_regions_disjoint :
    ∀ i j : ℕ, i < eventCount → j < eventCount → i + 1 < j →
      Disjoint (eventRegion i) (eventRegion j)
  ordinary_slot_indices_bound :
    ∀ i : ℕ, i ∈ ordinarySlotIndices → i ≤ r
  ordinary_slot_kind :
    ∀ i : ℕ, i ∈ ordinarySlotIndices →
      eventKind i = EndpointSidePrefixEventKind.ordinarySideSlot ∨
        eventKind i = EndpointSidePrefixEventKind.bendConnector
  ordinary_slot_relativeInterior_avoids_H :
    ∀ i : ℕ, i ∈ ordinarySlotIndices →
      (prefixPiece i).relativeInterior ∩ H =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  nonbeta_connector_spec :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          nonBetaEventIndex p ≤ r ∧
            eventKind (nonBetaEventIndex p) =
              EndpointSidePrefixEventKind.nonBetaCrossing ∧
              ∃ z : EuclideanSpace ℝ (Fin 2),
                z ∈ xPrefix ∧
                  chargePrefix z = p ∧
                    z ∈
                      (prefixPiece (nonBetaEventIndex p)).relativeInterior ∧
                      z ∈ H
  same_beta_event_middle :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA → p ∈ Rbeta →
        sameBetaEventIndex p = sameBetaBypassIndex p
  same_beta_block_data :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          EndpointSidePrefixSameBetaBlockData
            Aarc Barc BplusArc Rbeta H Bad p
            (prefixPiece (sameBetaEventIndex p - 2))
            (prefixPiece (sameBetaEventIndex p - 1))
            (prefixPiece (sameBetaEventIndex p))
            (prefixPiece (sameBetaEventIndex p + 1))
            (prefixPiece (sameBetaEventIndex p + 2))
  terminal_incoming_bound : terminalIncomingIndex ≤ r
  terminal_incoming_target :
    (prefixPiece terminalIncomingIndex).target = T.terminalGate Bad
  terminal_incoming_region_disjoint_Q :
    eventRegion terminalIncomingIndex ∩ Qx =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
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
  initial_piece_source :
    (prefixPiece 0).source = Aarc.source
  initial_piece_carrier_subset :
    (prefixPiece 0).carrier ⊆
      StartSector ∪
        ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2)))
  initial_piece_relativeInterior_subset :
    (prefixPiece 0).relativeInterior ⊆ StartSector
  prefix_source : (prefixPiece 0).source = Aarc.source
  prefix_target : (prefixPiece r).target = terminalSide.source
  prefix_consecutive_sources :
    ∀ i : ℕ, i < r →
      (prefixPiece i).target = (prefixPiece (i + 1)).source
  prefix_consecutive_meets :
    ∀ i : ℕ, i < r →
      (prefixPiece i).carrier ∩ (prefixPiece (i + 1)).carrier =
        ({(prefixPiece i).target} : Set (EuclideanSpace ℝ (Fin 2)))
  prefix_nonconsecutive_disjoint :
    ∀ i j : ℕ, i ≤ r → j ≤ r → i + 1 < j →
      Disjoint (prefixPiece i).carrier (prefixPiece j).carrier
  prefix_internal_gates_avoid :
    ∀ i : ℕ, i < r →
      (prefixPiece i).target ∉
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad)
  prefix_relative_interiors_avoid :
    ∀ i : ℕ, i ≤ r →
      (prefixPiece i).relativeInterior ∩
          (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ Bad) =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  xPrefix_spec :
    ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ xPrefix ↔
        (∃ i : ℕ, i ≤ r ∧ z ∈ (prefixPiece i).relativeInterior) ∧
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
              i ≤ r ∧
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
            i ≤ r ∧
              (prefixPiece i).relativeInterior ∩ H =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                (prefixPiece i).relativeInterior ∩ Rbeta =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  same_beta_bypass_attached :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          0 < sameBetaBypassIndex p ∧
            sameBetaBypassIndex p < r ∧
              (prefixPiece (sameBetaBypassIndex p)).source =
                sameBetaBypassSource p ∧
                (prefixPiece (sameBetaBypassIndex p)).target =
                  sameBetaBypassTarget p ∧
                  (prefixPiece (sameBetaBypassIndex p)).carrier ⊆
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
          (prefixPiece (sameBetaBypassIndex p - 1)).target =
            sameBetaBypassSource p ∧
            (prefixPiece (sameBetaBypassIndex p + 1)).source =
              sameBetaBypassTarget p ∧
              (prefixPiece (sameBetaBypassIndex p - 1)).carrier ∩
                  (prefixPiece (sameBetaBypassIndex p)).carrier =
                ({sameBetaBypassSource p} :
                  Set (EuclideanSpace ℝ (Fin 2))) ∧
                (prefixPiece (sameBetaBypassIndex p)).carrier ∩
                    (prefixPiece (sameBetaBypassIndex p + 1)).carrier =
                  ({sameBetaBypassTarget p} :
                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                  Disjoint
                    (prefixPiece (sameBetaBypassIndex p - 1)).carrier
                    (prefixPiece (sameBetaBypassIndex p + 1)).carrier
  same_beta_bypass_outer_splices :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          1 < sameBetaBypassIndex p ∧
            sameBetaBypassIndex p + 1 < r ∧
              (prefixPiece (sameBetaBypassIndex p - 2)).target =
                (prefixPiece (sameBetaBypassIndex p - 1)).source ∧
                (prefixPiece (sameBetaBypassIndex p + 1)).target =
                  (prefixPiece (sameBetaBypassIndex p + 2)).source ∧
                  (prefixPiece (sameBetaBypassIndex p - 2)).carrier ∩
                      (prefixPiece (sameBetaBypassIndex p - 1)).carrier =
                    ({(prefixPiece (sameBetaBypassIndex p - 2)).target} :
                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                    (prefixPiece (sameBetaBypassIndex p + 1)).carrier ∩
                        (prefixPiece (sameBetaBypassIndex p + 2)).carrier =
                      ({(prefixPiece (sameBetaBypassIndex p + 1)).target} :
                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                      Disjoint
                        (prefixPiece (sameBetaBypassIndex p - 2)).carrier
                        (prefixPiece (sameBetaBypassIndex p)).carrier ∧
                        Disjoint
                          (prefixPiece (sameBetaBypassIndex p - 2)).carrier
                          (prefixPiece (sameBetaBypassIndex p + 1)).carrier ∧
                          Disjoint
                            (prefixPiece (sameBetaBypassIndex p - 2)).carrier
                            (prefixPiece (sameBetaBypassIndex p + 2)).carrier ∧
                            Disjoint
                              (prefixPiece (sameBetaBypassIndex p - 1)).carrier
                              (prefixPiece (sameBetaBypassIndex p + 2)).carrier ∧
                              Disjoint
                                (prefixPiece (sameBetaBypassIndex p)).carrier
                                (prefixPiece (sameBetaBypassIndex p + 2)).carrier ∧
                                (prefixPiece (sameBetaBypassIndex p - 2)).target ∉
                                  (Aarc.carrier ∪ Barc.carrier ∪
                                    BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) ∧
                                  (prefixPiece (sameBetaBypassIndex p + 1)).target ∉
                                    (Aarc.carrier ∪ Barc.carrier ∪
                                      BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) ∧
                                    (prefixPiece (sameBetaBypassIndex p - 2)).relativeInterior ∩
                                        (Aarc.carrier ∪ Barc.carrier ∪
                                          BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                                      (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                      (prefixPiece (sameBetaBypassIndex p - 1)).relativeInterior ∩
                                          (Aarc.carrier ∪ Barc.carrier ∪
                                            BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                                        (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                        (prefixPiece (sameBetaBypassIndex p + 1)).relativeInterior ∩
                                            (Aarc.carrier ∪ Barc.carrier ∪
                                              BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
                                          (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                          (prefixPiece (sameBetaBypassIndex p + 2)).relativeInterior ∩
                                              (Aarc.carrier ∪ Barc.carrier ∪
                                                BplusArc.carrier ∪ Rbeta ∪ H ∪ Bad) =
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
    (prefixPiece r).carrier ∩ terminalSide.carrier =
      ({terminalSide.source} : Set (EuclideanSpace ℝ (Fin 2)))
  earlier_prefix_disjoint_terminal :
    ∀ i : ℕ, i < r →
      Disjoint (prefixPiece i).carrier terminalSide.carrier
  prefix_disjoint_terminal_connector :
    ∀ i : ℕ, i ≤ r →
      Disjoint (prefixPiece i).carrier terminalConnector.carrier
