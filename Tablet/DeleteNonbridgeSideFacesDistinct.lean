import Tablet.ComplementComponent
import Tablet.DrawingFaceComponent
import Tablet.PlaneFaceData
import Tablet.PolygonalSideStrips
import Tablet.PolygonalJordanSeparation
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.OrdinaryDrawingImageComplementOpen
import Tablet.PlaneFaceDataJordanCurveSideStripsSeparated
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Classical
noncomputable section

-- [TABLET NODE: DeleteNonbridgeSideFacesDistinct]
lemma DeleteNonbridgeSideFacesDistinct {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) (e : G.edgeFinset)
    (hconn : G.Connected) (he : ¬ G.IsBridge e.1) :
    ∃ d : G.Dart, d.edge = e.1 ∧ A.leftFace d ≠ A.leftFace d.symm := by
-- BODY
  sorry
