import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixMarkedEventCellsData
import Tablet.EndpointSidePrefixMarkedCellControlsData
import Tablet.EndpointSidePrefixTerminalReservedSetData
import Tablet.PolygonalArc
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTerminalReservedSetDataExists]
lemma EndpointSidePrefixTerminalReservedSetDataExists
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
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) :
    Nonempty
      (EndpointSidePrefixTerminalReservedSetData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I M) := by
-- BODY
  sorry
