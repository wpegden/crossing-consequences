import Tablet.EndpointSidePrefixCoherentComponentsData
import Tablet.EndpointSidePrefixCoherentConstructionDataExists
import Tablet.EndpointSidePrefixConstructiveMarkedEventCellsDataExists

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixCoherentComponentsDataExists]
lemma EndpointSidePrefixCoherentComponentsDataExists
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
      (EndpointSidePrefixCoherentComponentsData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T I) := by
-- BODY
  rcases EndpointSidePrefixConstructiveMarkedEventCellsDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I with ⟨M⟩
  rcases EndpointSidePrefixCoherentConstructionDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I M with ⟨C⟩
  exact ⟨C.toEndpointSidePrefixCoherentComponentsData⟩
