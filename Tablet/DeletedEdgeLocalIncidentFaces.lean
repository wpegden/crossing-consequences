import Tablet.PlaneFaceData
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarOrientedSeparatedTubeData
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalSideStrips
import Tablet.PlaneDrawingEdgeArcSideStripsAvoidImage
import Tablet.DartSuccessorPreservesFace

open Classical
noncomputable section

-- [TABLET NODE: DeletedEdgeLocalIncidentFaces]
lemma DeletedEdgeLocalIncidentFaces {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) (e : G.edgeFinset)
    (d : G.Dart) (hd : d.edge = e.1) :
    ∀ x ∈ (D.edgeArc e).relativeInterior,
      ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen U ∧ x ∈ U ∧
          U ∩ (OrdinaryDrawingImage G D)ᶜ ⊆
            A.faceSet (A.leftFace d) ∪ A.faceSet (A.leftFace d.symm) := by
-- BODY
  sorry
