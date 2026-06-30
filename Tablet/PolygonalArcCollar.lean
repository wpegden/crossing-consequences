import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollar]
lemma PolygonalArcCollar (γ : PolygonalArc) :
    ∃ leftStrip rightStrip : Set (EuclideanSpace ℝ (Fin 2)),
      leftStrip.Nonempty ∧ rightStrip.Nonempty ∧
        Disjoint leftStrip γ.carrier ∧ Disjoint rightStrip γ.carrier := by
-- BODY
  sorry
