import Tablet.PolygonalArcCompactAvoidanceScale
import Tablet.PolygonalArcCarrierCompact
import Tablet.PolygonalArcVertexAvoidsNonincidentSegment
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcSideStripsAvoidCompact]
lemma PolygonalArcSideStripsAvoidCompact (γ : PolygonalArc)
    (F : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCompact F →
      Disjoint F γ.carrier →
        ∃ S : PolygonalSideStrips γ, Disjoint S.collar F := by
-- BODY
  intro hF hFγ
  have hγcompact : IsCompact γ.carrier := PolygonalArcCarrierCompact γ
  obtain ⟨η, hηpos, hηavoid⟩ := PolygonalArcCompactAvoidanceScale γ F hF hFγ
  have hvertex_segment_disjoint :
      ∀ ⦃i j : ℕ⦄, (hi : i < γ.vertices.length) →
        (hj : j + 1 < γ.vertices.length) → i ≠ j → i ≠ j + 1 →
          Disjoint ({γ.vertices[i]} : Set (EuclideanSpace ℝ (Fin 2)))
            (segment ℝ γ.vertices[j] γ.vertices[j + 1]) := by
    intro i j hi hj hij hijs
    rw [Set.disjoint_left]
    intro x hx hxseg
    have hx' : x = γ.vertices[i] := by
      simpa using hx
    subst x
    exact PolygonalArcVertexAvoidsNonincidentSegment γ hi hj hij hijs hxseg
  sorry
