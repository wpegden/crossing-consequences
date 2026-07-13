import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.FinitePolygonalSet
import Tablet.EndpointSidePrefixMarkedEventCellsData
import Tablet.EndpointSidePrefixShrunkMarkedCellData
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalPathToPolygonalArc
import Tablet.PositiveSeparation
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixShrunkMarkedCellDataExists]
lemma EndpointSidePrefixShrunkMarkedCellDataExists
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
      (EndpointSidePrefixShrunkMarkedCellData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) := by
-- BODY
  sorry
