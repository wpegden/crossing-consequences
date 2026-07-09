import Tablet.PlaneFaceData
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalPath
import Tablet.DeletedEdgeDrawingImageComplementIdentity
import Tablet.DeletedEdgeLocalIncidentFaces
import Tablet.FinitePolygonalPerturbation
import Tablet.OrdinaryDrawingImageComplementOpen

open Classical
noncomputable section

-- [TABLET NODE: DeletedEdgePathAtomClassification]
lemma DeletedEdgePathAtomClassification {V : Type*} [Fintype V]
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
    (componentOf : Option A.Face → FaceDel)
    (hcomponent_eq :
      ∀ x y : Option A.Face,
        componentOf x = componentOf y ↔
          x = y ∨
            ((x = none ∨ x = some (A.leftFace d) ∨
                x = some (A.leftFace d.symm)) ∧
              (y = none ∨ y = some (A.leftFace d) ∨
                y = some (A.leftFace d.symm))))
    (γ : PolygonalPath) (x y : Option A.Face)
    (hx :
      γ.source ∈
        (match x with
        | none => (D.edgeArc e).relativeInterior
        | some F => A.faceSet F))
    (hy :
      γ.target ∈
        (match y with
        | none => (D.edgeArc e).relativeInterior
        | some F => A.faceSet F))
    (hγ :
      γ.carrier ⊆ (OrdinaryDrawingImage (G.deleteEdges {e.1}) Ddel)ᶜ) :
    componentOf x = componentOf y := by
-- BODY
  sorry
