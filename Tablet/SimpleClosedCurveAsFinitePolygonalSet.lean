import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonalArc
import Tablet.FinitePolygonalSet
import Tablet.PolygonalArcFinitePolygonalSet

open Classical
noncomputable section

-- [TABLET NODE: SimpleClosedCurveAsFinitePolygonalSet]
lemma SimpleClosedCurveAsFinitePolygonalSet
    (J : SimpleClosedPolygonalCurve) :
    ∃ K : FinitePolygonalSet, K.carrier = J.carrier := by
-- BODY
  classical
  have edge_arc_finite :
      ∀ γ : {γ : PolygonalArc // γ ∈ J.edgeArcs},
        ∃ K : FinitePolygonalSet, K.carrier = γ.1.carrier := by
    intro γ
    exact PolygonalArcFinitePolygonalSet γ.1
  let edgeSetPresentation :
      {γ : PolygonalArc // γ ∈ J.edgeArcs} → FinitePolygonalSet :=
    fun γ => Classical.choose (edge_arc_finite γ)
  have edgeSetPresentation_carrier :
      ∀ γ : {γ : PolygonalArc // γ ∈ J.edgeArcs},
        (edgeSetPresentation γ).carrier = γ.1.carrier := by
    intro γ
    exact Classical.choose_spec (edge_arc_finite γ)
  have hcarrier :
      J.carrier =
        ⋃ γ : {γ : PolygonalArc // γ ∈ J.edgeArcs},
          (edgeSetPresentation γ).carrier := by
    rw [J.carrier_eq]
    ext p
    constructor
    · intro hp
      rw [Set.mem_iUnion] at hp
      rcases hp with ⟨γ, hpγ⟩
      rw [Set.mem_iUnion]
      exact ⟨γ, by simpa [edgeSetPresentation_carrier γ] using hpγ⟩
    · intro hp
      rw [Set.mem_iUnion] at hp
      rcases hp with ⟨γ, hpγ⟩
      rw [Set.mem_iUnion]
      exact ⟨γ, by simpa [edgeSetPresentation_carrier γ] using hpγ⟩
  sorry
