import Mathlib.Tactic
import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingSegmentDirectionsNotSamePositiveRay
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartSourceEndpointRayCovers
import Tablet.PlaneDrawingDartUnitFirstGermsForRadii
import Tablet.PolygonalArc
import Tablet.PolygonalArcCarrierCompact
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartVertexLocalDiskIdentity]
lemma PlaneDrawingDartVertexLocalDiskIdentity {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D) :
    ∃ localDiskRadius : V → ℝ,
      ∃ germDirection :
        ∀ v : V, {d : G.Dart // d.toProd.1 = v} → EuclideanSpace ℝ (Fin 2),
      ∃ radialGerm :
        ∀ v : V, {d : G.Dart // d.toProd.1 = v} →
          Set (EuclideanSpace ℝ (Fin 2)),
        (∀ v : V, 0 < localDiskRadius v) ∧
        (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
          germDirection v d ≠ 0) ∧
        (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
          germDirection v d =
            (‖(A.dartArc d.1).vertices[1]'(Nat.lt_of_succ_le
                  (A.dartArc d.1).length_ge_two) - D.vertexPlacement v‖)⁻¹ •
              ((A.dartArc d.1).vertices[1]'(Nat.lt_of_succ_le
                  (A.dartArc d.1).length_ge_two) - D.vertexPlacement v)) ∧
        (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
          radialGerm v d =
            openSegment ℝ (D.vertexPlacement v)
              (D.vertexPlacement v + localDiskRadius v • germDirection v d)) ∧
        (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
          radialGerm v d ⊆ (D.edgeArc (A.dartEdge d.1)).carrier) ∧
        (∀ v : V,
          Metric.ball (D.vertexPlacement v) (localDiskRadius v) ∩
              OrdinaryDrawingImage G D =
            {D.vertexPlacement v} ∪
              ⋃ d : {d : G.Dart // d.toProd.1 = v}, radialGerm v d) := by
-- BODY
  sorry
