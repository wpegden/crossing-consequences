import Tablet.JordanLocalSideData
import Tablet.ComplementComponent
import Tablet.JordanLocalSideDistinctComponents
import Tablet.JordanGenericRayReachesLocalSide
import Tablet.JordanExteriorLocalSideUnbounded
import Tablet.JordanUnboundedComplementComponentUnique

open Classical
noncomputable section

-- [TABLET NODE: JordanRayComponentClassification]
lemma JordanRayComponentClassification
    (J : SimpleClosedPolygonalCurve) (S : JordanLocalSideData J) :
    ∃ boundedComponent unboundedComponent : Set (EuclideanSpace ℝ (Fin 2)),
      ComplementComponent J.carrier boundedComponent ∧
        ComplementComponent J.carrier unboundedComponent ∧
          boundedComponent ≠ unboundedComponent ∧
            ((S.leftRegion ⊆ boundedComponent ∧
                S.rightRegion ⊆ unboundedComponent) ∨
              (S.leftRegion ⊆ unboundedComponent ∧
                S.rightRegion ⊆ boundedComponent)) ∧
              (∀ F : Set (EuclideanSpace ℝ (Fin 2)),
                ComplementComponent J.carrier F →
                  F = boundedComponent ∨ F = unboundedComponent) ∧
                (∀ p : EuclideanSpace ℝ (Fin 2),
                  p ∈ J.carrierᶜ →
                    p ∈ boundedComponent ∨ p ∈ unboundedComponent) ∧
                  Bornology.IsBounded boundedComponent ∧
                    ¬ Bornology.IsBounded unboundedComponent := by
-- BODY
  sorry
