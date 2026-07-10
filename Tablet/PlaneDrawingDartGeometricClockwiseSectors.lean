import Mathlib.Tactic
import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.DartSuccessorFromLocalClockwiseNext
import Tablet.FinitePlanarClockwiseSuccessorSectors
import Tablet.OrdinaryDrawingSegmentDirectionsNotSamePositiveRay
import Tablet.PlanarClockwiseSweptTwoRayEndpointConesInSector
import Tablet.PlanarRot90Norm
import Tablet.PlanarRot90Orthogonal
import Tablet.PlanarSlitDiskEndpointConesAvoidRay
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartVertexLocalDiskIdentity
import Tablet.PlaneDrawingDartVertexSectorGeometry
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcReverse
import Tablet.PolygonalArcTerminalEndpointLeftCone

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartGeometricClockwiseSectors]
lemma PlaneDrawingDartGeometricClockwiseSectors {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D) :
    ∃ C : PlaneDrawingDartVertexSectorGeometry G D A,
      ∀ d : G.Dart,
        let rev : {e : G.Dart // e.toProd.1 = d.toProd.2} :=
          ⟨d.symm, by simp [SimpleGraph.Dart.symm]⟩
        let nxt : {e : G.Dart // e.toProd.1 = d.toProd.2} :=
          ⟨C.star.successor d, C.star.successor_tail d⟩
        ((∀ e : {e : G.Dart // e.toProd.1 = d.toProd.2}, e = rev) ∧
          C.successorSector d =
            Metric.ball (D.vertexPlacement d.toProd.2)
                (C.star.localDiskRadius d.toProd.2) \
              ({q | ∃ t : ℝ, 0 < t ∧
                q = D.vertexPlacement d.toProd.2 +
                  t • C.star.germDirection d.toProd.2 rev} ∪
                ({D.vertexPlacement d.toProd.2} :
                  Set (EuclideanSpace ℝ (Fin 2)))))
        ∨
        (∃ c s : ℝ,
          (s ≠ 0 ∨ c < 0) ∧
          C.star.germDirection d.toProd.2 nxt =
            c • C.star.germDirection d.toProd.2 rev -
              s • PlanarRot90 (C.star.germDirection d.toProd.2 rev) ∧
          C.successorSector d =
            (let base : EuclideanSpace ℝ (Fin 2) :=
              C.star.germDirection d.toProd.2 rev
             let baseChart : EuclideanSpace ℝ (Fin 2) →
                EuclideanSpace ℝ (Fin 2) :=
              fun z => D.vertexPlacement d.toProd.2 +
                z 0 • base + z 1 • PlanarRot90 base
             if 0 < s then
               baseChart ''
                {z : EuclideanSpace ℝ (Fin 2) |
                  z 0 ^ 2 + z 1 ^ 2 <
                    (C.star.localDiskRadius d.toProd.2 / ‖base‖) ^ 2 ∧
                  z 1 < 0 ∧ 0 < c * z 1 + s * z 0}
             else if s < 0 then
               baseChart ''
                {z : EuclideanSpace ℝ (Fin 2) |
                  z 0 ^ 2 + z 1 ^ 2 <
                    (C.star.localDiskRadius d.toProd.2 / ‖base‖) ^ 2 ∧
                  (z 1 < 0 ∨ 0 < c * z 1 + s * z 0)}
             else
               baseChart ''
                {z : EuclideanSpace ℝ (Fin 2) |
                  z 0 ^ 2 + z 1 ^ 2 <
                    (C.star.localDiskRadius d.toProd.2 / ‖base‖) ^ 2 ∧
                  z 1 < 0})) := by
-- BODY
  classical
  -- The remaining construction instantiates
  -- `FinitePlanarClockwiseSuccessorSectors` at each vertex using the local
  -- disk/germ data from `PlaneDrawingDartVertexLocalDiskIdentity`.
  sorry
