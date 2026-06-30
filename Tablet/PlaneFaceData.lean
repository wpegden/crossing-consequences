import Tablet.OrdinaryPolygonalDrawing
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneFaceData]
structure PlaneFaceData {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G) where
-- BODY
  Face : Type*
  [faceFintype : Fintype Face]
  leftFace : G.Dart → Face
  successor : G.Dart → G.Dart
  faceDegree : Face → ℕ
  faceDegree_eq :
    ∀ F : Face, faceDegree F = Fintype.card {d : G.Dart // leftFace d = F}
