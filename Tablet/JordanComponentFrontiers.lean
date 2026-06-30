import Tablet.JordanLocalSideData
import Tablet.ComplementComponent
import Tablet.SimpleClosedPolygonalCurveComplementOpen

open Classical
noncomputable section

-- [TABLET NODE: JordanComponentFrontiers]
lemma JordanComponentFrontiers
    (J : SimpleClosedPolygonalCurve) (S : JordanLocalSideData J)
    (inside outside : Set (EuclideanSpace ℝ (Fin 2))) :
    ComplementComponent J.carrier inside →
      ComplementComponent J.carrier outside →
        inside ≠ outside →
          ((S.leftRegion ⊆ inside ∧ S.rightRegion ⊆ outside) ∨
            (S.leftRegion ⊆ outside ∧ S.rightRegion ⊆ inside)) →
            (∀ p : EuclideanSpace ℝ (Fin 2),
              p ∈ J.carrierᶜ → p ∈ inside ∨ p ∈ outside) →
              frontier inside = J.carrier ∧ frontier outside = J.carrier := by
-- BODY
  sorry
