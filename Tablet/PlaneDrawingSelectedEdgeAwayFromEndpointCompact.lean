import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.OrdinaryDrawingImageCompact
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArcCarrierCompact

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingSelectedEdgeAwayFromEndpointCompact]
lemma PlaneDrawingSelectedEdgeAwayFromEndpointCompact {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (e : G.edgeFinset) (γ : PolygonalArc) :
    D.edgeArc e = γ →
      ∀ r₀ r₁ : ℝ, 0 < r₀ → 0 < r₁ →
        let A : Set (EuclideanSpace ℝ (Fin 2)) :=
          OrdinaryDrawingImageWithoutEdge G D e \
            (Metric.ball γ.source r₀ ∪ Metric.ball γ.target r₁)
        IsCompact A ∧ Disjoint A γ.carrier := by
-- BODY
  intro hγ r₀ r₁ hr₀ hr₁
  sorry
