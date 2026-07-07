import Tablet.PolygonalArcSideStripsAvoidCompact
import Tablet.OrdinaryDrawingImage
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingEdgeArcSideStripsAvoidImage]
lemma PlaneDrawingEdgeArcSideStripsAvoidImage {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (e : G.edgeFinset) (γ : PolygonalArc)
    (F : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCompact F →
      Disjoint F γ.carrier →
        D.edgeArc e = γ →
          ∃ S : PolygonalSideStrips γ,
            Disjoint S.collar F ∧
              S.collar ⊆ (OrdinaryDrawingImage G D)ᶜ ∪ γ.relativeInterior ∧
                S.leftStrip ⊆ (OrdinaryDrawingImage G D)ᶜ ∧
                  S.rightStrip ⊆ (OrdinaryDrawingImage G D)ᶜ := by
-- BODY
  sorry
