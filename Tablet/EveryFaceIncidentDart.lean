import Tablet.ComplementComponent
import Tablet.ConnectedGraphVertexIncidentDart
import Tablet.DrawingFaceComponent
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageCompact
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PlaneFaceDataEdgeInteriorLocalSideIncidentFace
import Tablet.PlaneFaceDataVertexSectorIncidentFace
import Tablet.PlaneFaceData
import Tablet.PolygonalArc
import Tablet.PolygonalSideStrips
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

open Classical
noncomputable section

-- [TABLET NODE: EveryFaceIncidentDart]
lemma EveryFaceIncidentDart {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) :
    G.Connected → 3 ≤ Fintype.card V → 0 < G.edgeFinset.card →
      ∀ F : A.Face, ∃ d : G.Dart, A.leftFace d = F := by
-- BODY
  intro hconn _hn hedge F
  have hFaceComponent :
      ComplementComponent (OrdinaryDrawingImage G D) (A.faceSet F) := by
    simpa [DrawingFaceComponent] using A.face_component F
  rcases hFaceComponent with
    ⟨hFaceNonempty, hFaceSubsetCompl, _hFaceConnected, _hFaceMax⟩
  rcases hFaceNonempty with ⟨p, hpF⟩
  have hpComplement : p ∈ (OrdinaryDrawingImage G D)ᶜ :=
    hFaceSubsetCompl hpF
  have hVertexIncident : ∀ v : V, ∃ d : G.Dart, d.toProd.2 = v :=
    ConnectedGraphVertexIncidentDart G hconn hedge
  have hVertexSectorIncident :
      ∀ (v : V) (y : EuclideanSpace ℝ (Fin 2)),
        y ∈ A.faceSet F →
          y ∈ Metric.ball (D.vertexPlacement v) (A.localDiskRadius v) →
            y ≠ D.vertexPlacement v →
              y ∈ (OrdinaryDrawingImage G D)ᶜ →
                ∃ d : G.Dart, A.leftFace d = F := by
    intro v y hyF hyBall hyNe hyCompl
    exact PlaneFaceDataVertexSectorIncidentFace G D A F v y hyF
      (hVertexIncident v) hyBall hyNe hyCompl
  have hEdgeInteriorIncident :
      ∀ (d : G.Dart) (x : EuclideanSpace ℝ (Fin 2)),
        x ∈ (A.dartArc d).relativeInterior →
          ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
            IsOpen U ∧ x ∈ U ∧
              ∀ y : EuclideanSpace ℝ (Fin 2),
                y ∈ A.faceSet F →
                  y ∈ U →
                    y ∈ (OrdinaryDrawingImage G D)ᶜ →
                      ∃ a : G.Dart, A.leftFace a = F :=
    PlaneFaceDataEdgeInteriorLocalSideIncidentFace G D A F
  sorry
