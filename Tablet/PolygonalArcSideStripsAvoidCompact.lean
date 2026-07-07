import Tablet.PolygonalArcCompactAvoidanceScale
import Tablet.PolygonalArcCarrierCompact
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
  sorry
