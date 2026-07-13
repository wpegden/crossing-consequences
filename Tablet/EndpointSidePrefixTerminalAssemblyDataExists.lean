import Tablet.EndpointSidePrefixCoherentComponentsDataExists
import Tablet.EndpointSidePrefixRealizedPieceDataExists
import Tablet.EndpointSidePrefixTerminalAssemblyData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTerminalAssemblyDataExists]
lemma EndpointSidePrefixTerminalAssemblyDataExists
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
      ∃ P : EndpointSidePrefixRealizedPieceData
          Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T S,
        Nonempty
          (EndpointSidePrefixTerminalAssemblyData
            Aarc Barc BplusArc Rbeta H Bad StartSector DeltaX Qx K XA T S P) := by
-- BODY
  rcases EndpointSidePrefixCoherentComponentsDataExists
      (Aarc := Aarc) (Barc := Barc) (BplusArc := BplusArc)
      (Rbeta := Rbeta) (H := H) (Bad := Bad)
      (StartSector := StartSector) (DeltaX := DeltaX) (Qx := Qx)
      (K := K) (XA := XA) (T := T) I with ⟨C⟩
  exact ⟨C.marked.S, C.P, ⟨C.U⟩⟩
