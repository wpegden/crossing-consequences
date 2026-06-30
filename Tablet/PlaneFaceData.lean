import Tablet.OrdinaryPolygonalDrawing
import Tablet.OrdinaryDrawingImage
import Tablet.DrawingFaceComponent
import Tablet.PolygonalSideStrips
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneFaceData]
structure PlaneFaceData {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G) where
-- BODY
  isPlane : D.crossingSet.card = 0
  Face : Type*
  [faceFintype : Fintype Face]
  faceSet : Face → Set (EuclideanSpace ℝ (Fin 2))
  face_component : ∀ F : Face, DrawingFaceComponent G D (faceSet F)
  faces_complete :
    ∀ C : Set (EuclideanSpace ℝ (Fin 2)),
      DrawingFaceComponent G D C → ∃! F : Face, faceSet F = C
  complement_point_face :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ (OrdinaryDrawingImage G D)ᶜ → ∃! F : Face, p ∈ faceSet F
  dartEdge : G.Dart → G.edgeFinset
  dartEdge_eq : ∀ d : G.Dart, (dartEdge d).1 = d.edge
  dartArc : G.Dart → PolygonalArc
  dartArc_carrier :
    ∀ d : G.Dart, (dartArc d).carrier = (D.edgeArc (dartEdge d)).carrier
  dartArc_source :
    ∀ d : G.Dart, (dartArc d).source = D.vertexPlacement d.toProd.1
  dartArc_target :
    ∀ d : G.Dart, (dartArc d).target = D.vertexPlacement d.toProd.2
  leftSideStrip : G.Dart → Set (EuclideanSpace ℝ (Fin 2))
  rightSideStrip : G.Dart → Set (EuclideanSpace ℝ (Fin 2))
  sideStripData :
    ∀ d : G.Dart, ∃ S : PolygonalSideStrips (dartArc d),
      leftSideStrip d = S.leftStrip ∧ rightSideStrip d = S.rightStrip
  leftFace : G.Dart → Face
  leftFace_contains :
    ∀ d : G.Dart, leftSideStrip d ⊆ faceSet (leftFace d)
  successor : Equiv.Perm G.Dart
  successor_tail : ∀ d : G.Dart, (successor d).toProd.1 = d.toProd.2
  successor_clockwise_sector :
    ∀ d : G.Dart,
      ∃ sector : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen sector ∧ IsConnected sector ∧
          sector ⊆ (OrdinaryDrawingImage G D)ᶜ ∧
            (sector ∩ leftSideStrip d).Nonempty ∧
              (sector ∩ leftSideStrip (successor d)).Nonempty
  faceDegree : Face → ℕ
  faceDegree_eq :
    ∀ F : Face, faceDegree F = Fintype.card {d : G.Dart // leftFace d = F}
