import Tablet.OrdinaryDrawingImage
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartArcEndpointAwaySeparation
import Tablet.PlaneDrawingDartCoherentSideStripsForPair
import Tablet.PlaneDrawingDartVertexSectorGeometry
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalArcTerminalEndpointLeftCone
import Tablet.PolygonalSideStrips
import Tablet.PolygonalSideStripsReverseOfSameCarrier
import Tablet.PositiveSeparation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartCoherentSideStripsExist]
lemma PlaneDrawingDartCoherentSideStripsExist {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D)
    (C : PlaneDrawingDartVertexSectorGeometry G D A) :
    ∃ sideStrips : ∀ d : G.Dart, PolygonalSideStrips (A.dartArc d),
      (∀ d : G.Dart, ((sideStrips d).leftStrip).Nonempty) ∧
        (∀ d : G.Dart, (sideStrips d).leftStrip ⊆
          (OrdinaryDrawingImage G D)ᶜ) ∧
          (∀ (d : G.Dart) (x : EuclideanSpace ℝ (Fin 2)),
            x ∈ (A.dartArc d).relativeInterior →
              ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
                IsOpen U ∧ x ∈ U ∧
                  U ∩ (OrdinaryDrawingImage G D)ᶜ ⊆
                    (sideStrips d).leftStrip ∪
                      (sideStrips d.symm).leftStrip) ∧
            (∀ d : G.Dart,
              (sideStrips d).rightStrip = (sideStrips d.symm).leftStrip) ∧
              (∀ d : G.Dart,
                (C.successorSector d ∩ (sideStrips d).leftStrip ∩
                  Metric.ball (D.vertexPlacement d.toProd.2)
                    (C.star.localDiskRadius d.toProd.2)).Nonempty) ∧
                (∀ d : G.Dart,
                  (C.successorSector d ∩
                    (sideStrips (C.star.successor d)).leftStrip ∩
                      Metric.ball (D.vertexPlacement d.toProd.2)
                        (C.star.localDiskRadius d.toProd.2)).Nonempty) := by
-- BODY
  sorry
