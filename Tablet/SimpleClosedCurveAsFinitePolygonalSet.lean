import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonalArc
import Tablet.FinitePolygonalSet

open Classical
noncomputable section

-- [TABLET NODE: SimpleClosedCurveAsFinitePolygonalSet]
lemma SimpleClosedCurveAsFinitePolygonalSet
    (J : SimpleClosedPolygonalCurve) :
    ∃ K : FinitePolygonalSet, K.carrier = J.carrier := by
-- BODY
  sorry
