import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalSideStrips
import Tablet.DrawingFaceComponent
import Tablet.ComplementComponent
import Tablet.OrdinaryDrawingImage
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollar]
lemma PolygonalArcCollar (γ : PolygonalArc)
    (F : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCompact F →
      Disjoint F γ.carrier →
        (∃ S : PolygonalSideStrips γ, Disjoint S.collar F) ∧
          ∀ {V : Type*} [Fintype V] (G : SimpleGraph V)
            [Fintype G.edgeSet] [DecidableRel G.Adj]
            (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
            (e : G.edgeFinset),
            D.edgeArc e = γ →
              ∃ S : PolygonalSideStrips γ,
                Disjoint S.collar F ∧
                  (∃! L : Set (EuclideanSpace ℝ (Fin 2)),
                    DrawingFaceComponent G D L ∧ S.leftStrip ⊆ L) ∧
                  (∃! R : Set (EuclideanSpace ℝ (Fin 2)),
                    DrawingFaceComponent G D R ∧ S.rightStrip ⊆ R) := by
-- BODY
  sorry
