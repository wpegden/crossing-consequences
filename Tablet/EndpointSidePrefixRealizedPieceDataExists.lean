import Tablet.EndpointSidePrefixCoherentComponentsDataExists
import Tablet.EndpointSidePrefixCorridorInputData
import Tablet.EndpointSidePrefixRealizedPieceData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixRealizedPieceDataExists]
lemma EndpointSidePrefixRealizedPieceDataExists
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : TerminalSectorAccess
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪ Rbeta ∪ H)
      DeltaX Qx BplusArc.target)
    (I : EndpointSidePrefixCorridorInputData
      Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T) :
    ∃ S : EndpointSidePrefixTraversalScheduleData
        Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T,
      Nonempty
        (EndpointSidePrefixRealizedPieceData
          Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T S) := by
-- BODY
  rcases EndpointSidePrefixCoherentComponentsDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I with ⟨C⟩
  exact ⟨C.marked.S, ⟨C.P⟩⟩
