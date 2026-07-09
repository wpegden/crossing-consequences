import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingSelectedEdgeAwayFromEndpointCompact
import Tablet.PolygonalArcCarrierCompact
import Tablet.PositiveSeparation
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartArcEndpointAwaySeparation]
lemma PlaneDrawingDartArcEndpointAwaySeparation {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D) (d : G.Dart) (r₀ r₁ : ℝ) :
    0 < r₀ →
      0 < r₁ →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x : EuclideanSpace ℝ (Fin 2),
            x ∈ OrdinaryDrawingImageWithoutEdge G D (A.dartEdge d) →
              x ∉ Metric.ball (A.dartArc d).source r₀ ∪
                Metric.ball (A.dartArc d).target r₁ →
                ∀ p : EuclideanSpace ℝ (Fin 2),
                  p ∈ (A.dartArc d).carrier →
                    δ ≤ dist x p := by
-- BODY
  sorry
