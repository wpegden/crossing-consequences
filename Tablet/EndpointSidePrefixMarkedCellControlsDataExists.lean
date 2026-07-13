import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixMarkedEventCellsData
import Tablet.EndpointSidePrefixMarkedCellControlsData
import Tablet.FinitePolygonalPerturbation
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalPathToPolygonalArc
import Tablet.PositiveSeparation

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
  sorry
