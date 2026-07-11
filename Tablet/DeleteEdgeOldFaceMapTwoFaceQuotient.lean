import Tablet.DeleteEdgeOldFaceMap
import Tablet.DeletedEdgeComplementComponents
import Tablet.DeletedEdgeDrawingImageComplementIdentity
import Tablet.DeletedEdgeLocalIncidentFaces
import Tablet.FinitePolygonalPerturbation
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.OrdinaryDrawingImageComplementOpen
import Tablet.PlaneFaceData

open Classical
noncomputable section

-- [TABLET NODE: DeleteEdgeOldFaceMapTwoFaceQuotient]
lemma DeleteEdgeOldFaceMapTwoFaceQuotient {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneFaceData G D) (e : G.edgeFinset)
    (Ddel : OrdinaryPolygonalDrawing (G.deleteEdges {e.1}))
    (Adel : PlaneFaceData (G.deleteEdges {e.1}) Ddel)
    (hvertex : Ddel.vertexPlacement = D.vertexPlacement)
    (hedges :
      ∀ ed : (G.deleteEdges {e.1}).edgeFinset,
        ∃ eG : G.edgeFinset, eG.1 = ed.1 ∧ eG.1 ≠ e.1 ∧
          Ddel.edgeArc ed = D.edgeArc eG)
    (d : G.Dart) (hd : d.edge = e.1)
    (hside : A.leftFace d ≠ A.leftFace d.symm) :
    ∃ oldToNew : A.Face → Adel.Face,
      (∀ F : A.Face, A.faceSet F ⊆ Adel.faceSet (oldToNew F)) ∧
        oldToNew (A.leftFace d) = oldToNew (A.leftFace d.symm) ∧
          (D.edgeArc e).relativeInterior ⊆
            Adel.faceSet (oldToNew (A.leftFace d)) ∧
            (∀ F F' : A.Face,
              oldToNew F = oldToNew F' ↔
                F = F' ∨
                  (F = A.leftFace d ∧ F' = A.leftFace d.symm) ∨
                    (F = A.leftFace d.symm ∧ F' = A.leftFace d)) ∧
              (∀ F : A.Face,
                F ≠ A.leftFace d → F ≠ A.leftFace d.symm →
                  Adel.faceSet (oldToNew F) = A.faceSet F) ∧
                (∀ Fdel : Adel.Face, ∃ F : A.Face, oldToNew F = Fdel) ∧
                  @Fintype.card Adel.Face Adel.faceFintype + 1 =
                    @Fintype.card A.Face A.faceFintype := by
-- BODY
  sorry
