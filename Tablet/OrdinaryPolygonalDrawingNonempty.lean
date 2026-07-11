import Tablet.OrdinaryPolygonalDrawing
import Tablet.OrdinaryDrawingAuxiliaryBendPointAvoidance
import Tablet.OrdinaryDrawingEmptyPartialData
import Tablet.OrdinaryDrawingFiniteEdgeOrder
import Tablet.OrdinaryDrawingPartialDataComplete
import Tablet.OrdinaryDrawingPartialDataOneEdgeAvoidance
import Tablet.TwoSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: OrdinaryPolygonalDrawingNonempty]
lemma OrdinaryPolygonalDrawingNonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Nonempty (OrdinaryPolygonalDrawing G) := by
-- BODY
  classical
  -- Paper construction: place the vertices injectively, then draw the edges
  -- one at a time through bend points avoiding a finite forbidden set.
  let E := EuclideanSpace ℝ (Fin 2)
  have finiteForbiddenArc :
      ∀ (a b : E)
        (points : Finset E)
        (segments : Finset (E × E))
        (lines : Finset (AffineSubspace ℝ E)),
        a ≠ b →
          (∀ s ∈ segments, s.1 ≠ s.2) →
            (∀ ℓ ∈ lines, (ℓ : Set E).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1) →
              ∃ z : E, ∃ Γ : PolygonalArc,
                z ∉ (points : Set E) ∧
                  (∀ ℓ ∈ lines, z ∉ (ℓ : Set E)) ∧
                    a ≠ z ∧
                      (¬ ∃ c : ℝ, b - a = c • (z - a)) ∧
                        Γ.source = a ∧ Γ.target = b := by
    intro a b points segments lines hab hseg hline
    obtain ⟨z, hzpoints, hzlines, _hzsupport, _hzparallelA, _hzparallelB, haz, hncol⟩ :=
      OrdinaryDrawingAuxiliaryBendPointAvoidance a b points segments lines hab hseg hline
    obtain ⟨Γ, hΓsource, hΓtarget, _hΓcarrier, _hΓrelativeInterior⟩ :=
      TwoSegmentPolygonalArc a z b haz hncol
    exact ⟨z, Γ, hzpoints, hzlines, haz, hncol, hΓsource, hΓtarget⟩
  obtain ⟨edgeOrder, hedgeOrder_nodup, hedgeOrder_cover⟩ :=
    OrdinaryDrawingFiniteEdgeOrder G
  obtain ⟨emptyPartial⟩ := OrdinaryDrawingEmptyPartialData G
  have completeFromFullPartial :
      ∀ P : OrdinaryDrawingPartialData G (Finset.univ : Finset G.edgeFinset),
        OrdinaryPolygonalDrawing G := by
    intro P
    exact OrdinaryDrawingPartialDataComplete G P
  have oneEdgeAvoidanceStep :=
    fun {drawn : Finset G.edgeFinset} (P : OrdinaryDrawingPartialData G drawn)
        (e : G.edgeFinset) (he : e ∉ drawn) =>
      OrdinaryDrawingPartialDataOneEdgeAvoidance G P e he
  sorry
