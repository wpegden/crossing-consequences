import Tablet.ConnectedSubsetContainedInUniqueComplementComponent
import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.DartSuccessorFromLocalClockwiseNext
import Tablet.DrawingFaceComponent
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.OrdinaryDrawingSegmentDirectionsNotSamePositiveRay
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartFirstGermsForRadii
import Tablet.PlaneDrawingDartSectorWitnessData
import Tablet.PlaneDrawingDartSideStripData
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PlaneDrawingSelectedEdgeAwayFromEndpointCompact
import Tablet.PolygonalArc
import Tablet.PolygonalArcCarrierCompact
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointCaps
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcOpenSegmentSubsetRelativeInterior
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalArcSourceEndpointRayCover
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartLocalGeometryDataExists]
lemma PlaneDrawingDartLocalGeometryDataExists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D) :
    ∃ B : PlaneDrawingDartVertexStarData G D A,
      ∃ S : PlaneDrawingDartSideStripData G D A B,
        Nonempty (PlaneDrawingDartSectorWitnessData G D A B S) := by
-- BODY
  classical
  have hSuccessorAssembly :
      ∀ (clockwiseNext : ∀ v : V, Equiv.Perm {d : G.Dart // d.toProd.1 = v}),
        (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
          clockwiseNext v d = d ↔
            ∀ e : {d : G.Dart // d.toProd.1 = v}, e = d) →
          ∃ successor : Equiv.Perm G.Dart,
            (∀ d : G.Dart, (successor d).toProd.1 = d.toProd.2) ∧
              (∀ d : G.Dart,
                successor d =
                  (clockwiseNext d.toProd.2
                    ⟨d.symm, by simp [SimpleGraph.Dart.symm]⟩).1) ∧
              (∀ d : G.Dart,
                (∀ e : {e : G.Dart // e.toProd.1 = d.toProd.2}, e.1 = d.symm) →
                  successor d = d.symm) := by
    intro clockwiseNext hnext
    exact DartSuccessorFromLocalClockwiseNext G clockwiseNext hnext
  have hFirstGermsForRadii :
      ∀ (R : V → ℝ), (∀ v : V, 0 < R v) →
        ∃ germDirection :
            ∀ v : V, {d : G.Dart // d.toProd.1 = v} →
              EuclideanSpace ℝ (Fin 2),
          ∃ radialGerm :
            ∀ v : V, {d : G.Dart // d.toProd.1 = v} →
              Set (EuclideanSpace ℝ (Fin 2)),
            (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
              germDirection v d ≠ 0) ∧
            (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
              ∃ r : ℝ, 0 < r ∧ r ≤ R v ∧
                radialGerm v d =
                  openSegment ℝ (D.vertexPlacement v)
                    (D.vertexPlacement v + r • germDirection v d)) ∧
            (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
              radialGerm v d ⊆ (D.edgeArc (A.dartEdge d.1)).carrier) := by
    intro R hR
    exact PlaneDrawingDartFirstGermsForRadii G D A R hR
  sorry
