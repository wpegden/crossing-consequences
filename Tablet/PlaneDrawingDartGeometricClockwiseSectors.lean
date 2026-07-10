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
  rcases PlaneDrawingDartVertexLocalDiskIdentity G D hD A with
    ⟨localDiskRadius, germDirection, radialGerm, hlocalDiskRadius_pos,
      hgermDirection_ne_zero, hgermDirection_eq_normalized_first,
      hradialGerm_eq_openSegment, hradialGerm_subset_dartArc,
      hlocalDisk_meets_drawing⟩
  have hposRayDistinct :
      ∀ (v : V) [Nonempty {d : G.Dart // d.toProd.1 = v}]
        {i j : {d : G.Dart // d.toProd.1 = v}},
        (∃ t : ℝ, 0 < t ∧ germDirection v j = t • germDirection v i) → i = j := by
    intro v _ i j hsame
    have hi_oriented := A.dartArc_orientation i.1
    have hj_oriented := A.dartArc_orientation j.1
    have hi_edge : (A.dartEdge i.1).1 = i.1.edge := A.dartEdge_eq i.1
    have hj_edge : (A.dartEdge j.1).1 = j.1.edge := A.dartEdge_eq j.1
    -- The remaining local argument splits on `hi_oriented` and `hj_oriented`.
    -- In each case the normalized first-germ relation is converted to a
    -- positive-ray relation between stored first/last edge-arc segments, then
    -- `OrdinaryDrawingSegmentDirectionsNotSamePositiveRay` handles distinct
    -- stored edges and simple-graph dart extensionality handles equal edges.
    sorry
  have finiteSectorAt :
      ∀ (v : V) [Nonempty {d : G.Dart // d.toProd.1 = v}],
        ∃ clockwiseNext : Equiv.Perm {d : G.Dart // d.toProd.1 = v}, True := by
    intro v _
    rcases
      FinitePlanarClockwiseSuccessorSectors
        (p := D.vertexPlacement v) (ρ := localDiskRadius v)
        (u := germDirection v)
        (hρ := hlocalDiskRadius_pos v)
        (hu := hgermDirection_ne_zero v)
        (hposRayDistinct := hposRayDistinct v) with
    ⟨clockwiseNext, _fullClockwiseTurn, _clockwiseTurn, _sector, _hprops⟩
    exact ⟨clockwiseNext, trivial⟩
  -- The remaining construction packages the finite sector data together with
  -- the local disk identity and endpoint cone access fields into
  -- `PlaneDrawingDartVertexSectorGeometry`.
  sorry
