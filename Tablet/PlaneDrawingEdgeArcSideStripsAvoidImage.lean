import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalArcSideStripsAvoidCompact
import Tablet.PolygonalSideStrips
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
  intro hF hFγ hγ
  have hCompactSupport :
      ∃ S : PolygonalSideStrips γ, Disjoint S.collar F :=
    PolygonalArcSideStripsAvoidCompact γ F hF hFγ
  have hNoInteriorMeet :
      ∀ ⦃e₁ e₂ : G.edgeFinset⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
        e₁ ≠ e₂ →
          p ∈ (D.edgeArc e₁).relativeInterior →
            p ∈ (D.edgeArc e₂).relativeInterior → False :=
    CrossingFreeEdgeInteriorDisjoint G D hD
  have hSelectedNoOtherInterior :
      ∀ ⦃f : G.edgeFinset⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
        e ≠ f →
          p ∈ γ.relativeInterior →
            p ∈ (D.edgeArc f).relativeInterior → False := by
    intro f p hef hpγ hpf
    exact hNoInteriorMeet (e₁ := e) (e₂ := f) (p := p) hef
      (by simpa [hγ] using hpγ) hpf
  -- The remaining obligation is the drawing-aware endpoint aperture and
  -- capped-collar construction, not the compact-avoidance collar alone.
  sorry
