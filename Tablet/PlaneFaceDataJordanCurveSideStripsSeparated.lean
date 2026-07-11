import Tablet.ComplementComponent
import Tablet.DrawingFaceComponent
import Tablet.OrdinaryDrawingImage
import Tablet.PlaneFaceData
import Tablet.PolygonalArc
import Tablet.PolygonalJordanSeparation
import Tablet.PolygonalSideStrips
import Tablet.SimpleClosedPolygonalCurve

open Classical
noncomputable section

-- [TABLET NODE: PlaneFaceDataJordanCurveSideStripsSeparated]
lemma PlaneFaceDataJordanCurveSideStripsSeparated {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (A : PlaneFaceData G D)
    (J : SimpleClosedPolygonalCurve) (d : G.Dart)
    (hJsubset : J.carrier ⊆ OrdinaryDrawingImage G D)
    (hedge :
      ∃ γ : {γ : PolygonalArc // γ ∈ J.edgeArcs},
        γ.1.carrier = (A.dartArc d).carrier ∧
          γ.1.source = (A.dartArc d).source ∧
            γ.1.target = (A.dartArc d).target) :
    ∃ Cleft Cright : Set (EuclideanSpace ℝ (Fin 2)),
      ComplementComponent J.carrier Cleft ∧
        ComplementComponent J.carrier Cright ∧
          Cleft ≠ Cright ∧
            (A.leftSideStrip d).Nonempty ∧
              (A.leftSideStrip d.symm).Nonempty ∧
                A.leftSideStrip d ⊆ Cleft ∧
                  A.leftSideStrip d.symm ⊆ Cright := by
-- BODY
  sorry
