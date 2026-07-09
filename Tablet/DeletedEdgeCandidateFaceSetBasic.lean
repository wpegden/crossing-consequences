import Tablet.PlaneFaceData
import Tablet.DrawingFaceComponent
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalSideStrips
import Tablet.DeletedEdgeDrawingImageComplementIdentity
import Tablet.DeletedEdgeLocalIncidentFaces

open Classical
noncomputable section

-- [TABLET NODE: DeletedEdgeCandidateFaceSetBasic]
lemma DeletedEdgeCandidateFaceSetBasic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneFaceData G D) (e : G.edgeFinset)
    (Ddel : OrdinaryPolygonalDrawing (G.deleteEdges {e.1}))
    (hvertex : Ddel.vertexPlacement = D.vertexPlacement)
    (hedges :
      ∀ ed : (G.deleteEdges {e.1}).edgeFinset,
        ∃ eG : G.edgeFinset, eG.1 = ed.1 ∧ eG.1 ≠ e.1 ∧
          Ddel.edgeArc ed = D.edgeArc eG)
    (d : G.Dart) (hd : d.edge = e.1) (FaceDel : Type*)
    (faceDelFintype : Fintype FaceDel)
    (componentOf : Option A.Face → FaceDel)
    (hcomponent_surj : Function.Surjective componentOf)
    (hcomponent_eq :
      ∀ x y : Option A.Face,
        componentOf x = componentOf y ↔
          x = y ∨
            ((x = none ∨ x = some (A.leftFace d) ∨
                x = some (A.leftFace d.symm)) ∧
              (y = none ∨ y = some (A.leftFace d) ∨
                y = some (A.leftFace d.symm))))
    (faceSetDel : FaceDel → Set (EuclideanSpace ℝ (Fin 2)))
    (hfaceSetDel :
      ∀ (Q : FaceDel) (p : EuclideanSpace ℝ (Fin 2)),
        p ∈ faceSetDel Q ↔
          (∃ F : A.Face, componentOf (some F) = Q ∧ p ∈ A.faceSet F) ∨
            (componentOf none = Q ∧ p ∈ (D.edgeArc e).relativeInterior)) :
    ∀ Q : FaceDel,
      (faceSetDel Q).Nonempty ∧
        faceSetDel Q ⊆
          (OrdinaryDrawingImage (G.deleteEdges {e.1}) Ddel)ᶜ ∧
          IsConnected (faceSetDel Q) := by
-- BODY
  sorry
