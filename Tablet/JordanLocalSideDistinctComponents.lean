import Tablet.JordanLocalSideData
import Tablet.ComplementComponent
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.FinitePolygonalPerturbation
import Tablet.ClosedPolygonalPathEvenIntersections
import Tablet.PolygonalPathIntersectionMultiplicity
import Tablet.SimpleClosedPolygonalCurveComplementOpen
import Tablet.SimpleClosedCurveAsFinitePolygonalSet

open Classical
noncomputable section

-- [TABLET NODE: JordanLocalSideDistinctComponents]
lemma JordanLocalSideDistinctComponents
    (J : SimpleClosedPolygonalCurve) (S : JordanLocalSideData J) :
    ∃ leftComponent rightComponent : Set (EuclideanSpace ℝ (Fin 2)),
      ComplementComponent J.carrier leftComponent ∧
        ComplementComponent J.carrier rightComponent ∧
          leftComponent ≠ rightComponent ∧
            S.leftRegion ⊆ leftComponent ∧
              S.rightRegion ⊆ rightComponent := by
-- BODY
  sorry
