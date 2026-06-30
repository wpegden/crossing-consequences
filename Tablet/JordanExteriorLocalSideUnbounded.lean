import Tablet.JordanLocalSideData

open Classical
noncomputable section

-- [TABLET NODE: JordanExteriorLocalSideUnbounded]
lemma JordanExteriorLocalSideUnbounded
    (J : SimpleClosedPolygonalCurve) (S : JordanLocalSideData J) :
    ∃ T : Set (EuclideanSpace ℝ (Fin 2)),
      T.Nonempty ∧ T ⊆ J.carrierᶜ ∧ IsConnected T ∧
        ¬ Bornology.IsBounded T ∧
          ((T ∩ S.leftRegion).Nonempty ∨ (T ∩ S.rightRegion).Nonempty) := by
-- BODY
  sorry
