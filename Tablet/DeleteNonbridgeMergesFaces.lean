import Tablet.PlaneFaceData
import Tablet.PolygonalArcCollar
import Tablet.PolygonalJordanSeparation
import Tablet.FinitePolygonalPerturbation
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Classical
noncomputable section

-- [TABLET NODE: DeleteNonbridgeMergesFaces]
lemma DeleteNonbridgeMergesFaces {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) (e : G.edgeFinset)
    (he : ¬ G.IsBridge e.1) :
    ∃ f' : ℕ, f' + 1 = @Fintype.card A.Face A.faceFintype := by
-- BODY
  sorry
