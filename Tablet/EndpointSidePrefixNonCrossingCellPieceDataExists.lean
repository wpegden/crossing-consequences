import Tablet.EndpointSidePrefixNonCrossingCellPieceData
import Tablet.EndpointSidePrefixShrunkMarkedCellData
import Tablet.PolygonalPathConcat
import Tablet.PolygonalPathSegment
import Tablet.PolygonalPathToPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixNonCrossingCellPieceDataExists]
lemma EndpointSidePrefixNonCrossingCellPieceDataExists
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T)
    (M : EndpointSidePrefixShrunkMarkedCellData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) :
    Nonempty
      (EndpointSidePrefixNonCrossingCellPieceData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I M) := by
-- BODY
  sorry
