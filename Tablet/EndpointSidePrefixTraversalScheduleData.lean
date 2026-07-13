import Tablet.EndpointSidePrefixEventKind
import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTraversalScheduleData]
structure EndpointSidePrefixTraversalScheduleData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target) where
-- BODY
  r : ℕ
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
  sameBetaBypassIndex :
    EuclideanSpace ℝ (Fin 2) → ℕ
  terminalIncomingIndex : ℕ
  terminalAccessIndex : ℕ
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
  event_nonconsecutive_regions_disjoint :
    ∀ i j : ℕ, i < eventCount → j < eventCount → i + 1 < j →
      Disjoint (eventRegion i) (eventRegion j)
  ordinary_slot_indices_bound :
    ∀ i : ℕ, i ∈ ordinarySlotIndices → i ≤ r
  ordinary_slot_kind :
    ∀ i : ℕ, i ∈ ordinarySlotIndices →
      eventKind i = EndpointSidePrefixEventKind.ordinarySideSlot ∨
        eventKind i = EndpointSidePrefixEventKind.bendConnector
  nonbeta_event_kind :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∉ Rbeta →
          nonBetaEventIndex p ≤ r ∧
            eventKind (nonBetaEventIndex p) =
              EndpointSidePrefixEventKind.nonBetaCrossing
  same_beta_event_middle :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA → p ∈ Rbeta →
        sameBetaEventIndex p = sameBetaBypassIndex p
  terminal_incoming_bound : terminalIncomingIndex ≤ r
  terminal_incoming_region_disjoint_Q :
    eventRegion terminalIncomingIndex ∩ Qx =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
