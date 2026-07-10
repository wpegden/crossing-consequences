import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartArcEndpointAwaySeparation
import Tablet.PlaneDrawingDartVertexSectorGeometry
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollarCompatibleOrientedTubeData
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcCollarVertexLocalPieceData
import Tablet.PolygonalArcEndpointIsolation
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcEndpointLeftHalfTubeSubsetLeftCones
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcTerminalEndpointLeftCone
import Tablet.PolygonalSideStrips
import Tablet.PolygonalSideStripsReverseOfSameCarrier
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartCoherentSideStripsForPair]
lemma PlaneDrawingDartCoherentSideStripsForPair {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D)
    (C : PlaneDrawingDartVertexSectorGeometry G D A) (d : G.Dart) :
    ∃ S : PolygonalSideStrips (A.dartArc d),
      ∃ T : PolygonalSideStrips (A.dartArc d.symm),
        S.rightStrip = T.leftStrip ∧
          T.rightStrip = S.leftStrip ∧
            S.leftStrip.Nonempty ∧
              T.leftStrip.Nonempty ∧
                S.leftStrip ⊆ (OrdinaryDrawingImage G D)ᶜ ∧
                  T.leftStrip ⊆ (OrdinaryDrawingImage G D)ᶜ ∧
                    (∀ x : EuclideanSpace ℝ (Fin 2),
                      x ∈ (A.dartArc d).relativeInterior →
                        ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
                          IsOpen U ∧ x ∈ U ∧
                            U ∩ (OrdinaryDrawingImage G D)ᶜ ⊆
                              S.leftStrip ∪ T.leftStrip) ∧
                      (∀ x : EuclideanSpace ℝ (Fin 2),
                        x ∈ (A.dartArc d.symm).relativeInterior →
                          ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
                            IsOpen U ∧ x ∈ U ∧
                              U ∩ (OrdinaryDrawingImage G D)ᶜ ⊆
                                T.leftStrip ∪ S.leftStrip) ∧
                        (C.successorSector d ∩ S.leftStrip ∩
                          Metric.ball (D.vertexPlacement d.toProd.2)
                            (C.star.localDiskRadius d.toProd.2)).Nonempty ∧
                          (C.successorSector d.symm ∩ T.leftStrip ∩
                            Metric.ball (D.vertexPlacement d.symm.toProd.2)
                              (C.star.localDiskRadius d.symm.toProd.2)).Nonempty ∧
                            (∀ p : G.Dart, C.star.successor p = d →
                              (C.successorSector p ∩ S.leftStrip ∩
                                Metric.ball (D.vertexPlacement p.toProd.2)
                                  (C.star.localDiskRadius p.toProd.2)).Nonempty) ∧
                              (∀ p : G.Dart, C.star.successor p = d.symm →
                                (C.successorSector p ∩ T.leftStrip ∩
                                  Metric.ball (D.vertexPlacement p.toProd.2)
                                    (C.star.localDiskRadius p.toProd.2)).Nonempty) := by
-- BODY
  sorry
