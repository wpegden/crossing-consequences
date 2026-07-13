import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixMarkedEventCellsDataExists
import Tablet.EndpointSidePrefixTraversalScheduleData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTraversalScheduleDataExists]
lemma EndpointSidePrefixTraversalScheduleDataExists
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
      (EndpointSidePrefixTraversalScheduleData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T) := by
-- BODY
  rcases EndpointSidePrefixMarkedEventCellsDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I with ⟨M⟩
  exact ⟨M.S⟩
