import Tablet.PlaneFaceData
import Tablet.DrawingFaceComponent
import Tablet.ComplementComponent
import Tablet.FiniteAuxiliaryFaceQuotient
import Tablet.OrdinaryDrawingImage
import Tablet.DeletedEdgeDrawingImageComplementIdentity
import Tablet.OrdinaryDrawingImageComplementOpen
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalSideStrips
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.FinitePolygonalPerturbation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Classical
noncomputable section

-- [TABLET NODE: DeletedEdgeComplementComponents]
lemma DeletedEdgeComplementComponents {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) (e : G.edgeFinset)
    (Ddel : OrdinaryPolygonalDrawing (G.deleteEdges {e.1}))
    (hvertex : Ddel.vertexPlacement = D.vertexPlacement)
    (hedges :
      ∀ ed : (G.deleteEdges {e.1}).edgeFinset,
        ∃ eG : G.edgeFinset, eG.1 = ed.1 ∧ eG.1 ≠ e.1 ∧
          Ddel.edgeArc ed = D.edgeArc eG)
    (d : G.Dart) (hd : d.edge = e.1) :
    let sideAtom : Option A.Face → Prop :=
      fun x => x = none ∨ x = some (A.leftFace d) ∨ x = some (A.leftFace d.symm)
    ∃ (FaceDel : Type*) (_faceDelFintype : Fintype FaceDel)
        (faceSetDel : FaceDel → Set (EuclideanSpace ℝ (Fin 2)))
        (componentOf : Option A.Face → FaceDel),
      (OrdinaryDrawingImage (G.deleteEdges {e.1}) Ddel)ᶜ =
          (OrdinaryDrawingImage G D)ᶜ ∪ (D.edgeArc e).relativeInterior ∧
        Function.Surjective componentOf ∧
          (∀ x y : Option A.Face,
            componentOf x = componentOf y ↔ x = y ∨ (sideAtom x ∧ sideAtom y)) ∧
            (∀ (Q : FaceDel) (p : EuclideanSpace ℝ (Fin 2)),
              p ∈ faceSetDel Q ↔
                (∃ F : A.Face, componentOf (some F) = Q ∧ p ∈ A.faceSet F) ∨
                  (componentOf none = Q ∧ p ∈ (D.edgeArc e).relativeInterior)) ∧
              (∀ Q : FaceDel,
                DrawingFaceComponent (G.deleteEdges {e.1}) Ddel (faceSetDel Q)) ∧
                (∀ C : Set (EuclideanSpace ℝ (Fin 2)),
                  DrawingFaceComponent (G.deleteEdges {e.1}) Ddel C →
                    ∃! Q : FaceDel, faceSetDel Q = C) ∧
                  ∀ p : EuclideanSpace ℝ (Fin 2),
                    p ∈ (OrdinaryDrawingImage (G.deleteEdges {e.1}) Ddel)ᶜ →
                      ∃! Q : FaceDel, p ∈ faceSetDel Q := by
-- BODY
  letI : Fintype A.Face := A.faceFintype
  rcases FiniteAuxiliaryFaceQuotient A.Face (A.leftFace d) (A.leftFace d.symm) with
    ⟨FaceDel, faceDelFintype, componentOf, hcomponent_surj, hcomponent_eq⟩
  let faceSetDel : FaceDel → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun Q =>
      {p |
        (∃ F : A.Face, componentOf (some F) = Q ∧ p ∈ A.faceSet F) ∨
          (componentOf none = Q ∧ p ∈ (D.edgeArc e).relativeInterior)}
  refine ⟨FaceDel, faceDelFintype, faceSetDel, componentOf, ?_, ?_⟩
  · exact DeletedEdgeDrawingImageComplementIdentity G D hD e Ddel hvertex hedges
  refine ⟨hcomponent_surj, ?_⟩
  refine ⟨?_, ?_⟩
  · intro x y
    simpa using hcomponent_eq x y
  refine ⟨?_, ?_⟩
  · intro Q p
    rfl
  refine ⟨?_, ?_⟩
  · sorry
  refine ⟨?_, ?_⟩
  · sorry
  sorry
