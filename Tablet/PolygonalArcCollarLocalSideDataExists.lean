import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExists
import Tablet.PolygonalArcCollarLocalTopologyDataExists
import Tablet.PolygonalArcCollarSeparatedTubeDataExists
import Tablet.PolygonalArcCollarVertexLocalPieceDataExists

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarLocalSideDataExists]
lemma PolygonalArcCollarLocalSideDataExists (γ : PolygonalArc) {η : ℝ}
    (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments) :
    ∃ orientedTubes :
        PolygonalArcCollarOrientedSeparatedTubeData γ controlRadii middleSegments
          forbiddenMargins,
      ∃ vertexLocalPieces :
          PolygonalArcCollarVertexLocalPieceData γ controlRadii middleSegments
            forbiddenMargins orientedTubes.toPolygonalArcCollarSeparatedTubeData,
        Nonempty
          (PolygonalArcCollarLocalSideData γ controlRadii middleSegments
            forbiddenMargins orientedTubes vertexLocalPieces) := by
-- BODY
  rcases PolygonalArcCollarCompatibleOrientedTubeDataExists γ controlRadii
      middleSegments forbiddenMargins with
    ⟨compatibleTubes⟩
  rcases PolygonalArcCollarVertexLocalPieceDataExists γ controlRadii middleSegments
      forbiddenMargins
      compatibleTubes.orientedTubes.toPolygonalArcCollarSeparatedTubeData with
    ⟨vertexLocalPieces⟩
  rcases PolygonalArcCollarLocalTopologyDataExists γ controlRadii middleSegments
      forbiddenMargins compatibleTubes vertexLocalPieces with
    ⟨localTopology⟩
  refine ⟨compatibleTubes.orientedTubes, vertexLocalPieces, ?_⟩
  exact
    ⟨{ vertexCollar := localTopology.vertexCollar
       leftSidePiece := localTopology.leftSidePiece
       rightSidePiece := localTopology.rightSidePiece
       vertexCollar_open := localTopology.vertexCollar_open
       leftSidePiece_open := localTopology.leftSidePiece_open
       rightSidePiece_open := localTopology.rightSidePiece_open
       vertexCollar_subset_vertexDisk := localTopology.vertexCollar_subset_vertexDisk
       interior_vertexCollar_eq_vertexDisk :=
        localTopology.interior_vertexCollar_eq_vertexDisk
       endpoint_vertexCollar_omits_vertex :=
        localTopology.endpoint_vertexCollar_omits_vertex
       vertexCollar_subset_eta_neighborhood :=
        localTopology.vertexCollar_subset_eta_neighborhood
       vertexCollar_carrier_subset_incident_segments :=
        localTopology.vertexCollar_carrier_subset_incident_segments
       outgoing_germ_subset_vertexCollar :=
        localTopology.outgoing_germ_subset_vertexCollar
       incoming_germ_subset_vertexCollar :=
        localTopology.incoming_germ_subset_vertexCollar
       leftSidePiece_subset_vertexCollar :=
        localTopology.leftSidePiece_subset_vertexCollar
       rightSidePiece_subset_vertexCollar :=
        localTopology.rightSidePiece_subset_vertexCollar
       leftSidePiece_connected := localTopology.leftSidePiece_connected
       rightSidePiece_connected := localTopology.rightSidePiece_connected
       leftSidePiece_disjoint_carrier :=
        localTopology.leftSidePiece_disjoint_carrier
       rightSidePiece_disjoint_carrier :=
        localTopology.rightSidePiece_disjoint_carrier
       local_sidePieces_disjoint := localTopology.local_sidePieces_disjoint
       leftHalf_disjoint_carrier := by
        sorry
       rightHalf_disjoint_carrier := by
        sorry
       leftHalf_disjoint_rightHalf := by
        sorry
       leftHalf_inter_vertexCollar_subset_leftSidePiece :=
        localTopology.leftHalf_inter_vertexCollar_subset_leftSidePiece
       rightHalf_inter_vertexCollar_subset_rightSidePiece :=
        localTopology.rightHalf_inter_vertexCollar_subset_rightSidePiece
       vertexCollar_without_arc := localTopology.vertexCollar_without_arc
       outgoingLeftAttachment_subset_leftSidePiece :=
        localTopology.outgoingLeftAttachment_subset_leftSidePiece
       outgoingRightAttachment_subset_rightSidePiece :=
        localTopology.outgoingRightAttachment_subset_rightSidePiece
       incomingLeftAttachment_subset_leftSidePiece :=
        localTopology.incomingLeftAttachment_subset_leftSidePiece
       incomingRightAttachment_subset_rightSidePiece :=
        localTopology.incomingRightAttachment_subset_rightSidePiece }⟩
