import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonallyPathConnected
import Tablet.ComplementComponent
import Tablet.CurveLocalSideSeparation
import Tablet.JordanLocalSideData
import Tablet.JordanLocalSideConstruction
import Tablet.JordanRayComponentClassification
import Tablet.JordanComponentFrontiers
import Tablet.SimpleClosedPolygonalCurveComplementOpen
import Tablet.OpenConnectedComponentPolygonallyConnected

open Classical
noncomputable section

-- [TABLET NODE: PolygonalJordanSeparation]
lemma PolygonalJordanSeparation (J : SimpleClosedPolygonalCurve) :
    ∃ inside outside : Set (EuclideanSpace ℝ (Fin 2)),
      inside ≠ outside ∧
        ComplementComponent J.carrier inside ∧
          ComplementComponent J.carrier outside ∧
            (∀ F : Set (EuclideanSpace ℝ (Fin 2)),
              ComplementComponent J.carrier F → F = inside ∨ F = outside) ∧
              (∀ p : EuclideanSpace ℝ (Fin 2),
                p ∈ J.carrierᶜ → p ∈ inside ∨ p ∈ outside) ∧
                Bornology.IsBounded inside ∧
                  ¬ Bornology.IsBounded outside ∧
                    PolygonallyPathConnected inside ∧
                      PolygonallyPathConnected outside ∧
                        frontier inside = J.carrier ∧
                          frontier outside = J.carrier ∧
                            CurveLocalSideSeparation J inside outside := by
-- BODY
  sorry
