import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixFiniteCorridorCellData
import Tablet.EndpointSidePrefixTraversalScheduleData
import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalPath
import Tablet.PolygonalPathConcat
import Tablet.PolygonalPathSegment
import Tablet.PositiveSeparation
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixFiniteCorridorCellDataExists]
lemma EndpointSidePrefixFiniteCorridorCellDataExists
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
      (EndpointSidePrefixFiniteCorridorCellData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) := by
-- BODY
  sorry
