import Tablet.ComplementComponent
import Tablet.SimpleClosedCurveAsFinitePolygonalSet
import Tablet.FinitePolygonalSet

open Classical
noncomputable section

-- [TABLET NODE: JordanUnboundedComplementComponentUnique]
lemma JordanUnboundedComplementComponentUnique
    (J : SimpleClosedPolygonalCurve)
    (F G : Set (EuclideanSpace ℝ (Fin 2))) :
    ComplementComponent J.carrier F →
      ComplementComponent J.carrier G →
        ¬ Bornology.IsBounded F →
          ¬ Bornology.IsBounded G →
            F = G := by
-- BODY
  sorry
