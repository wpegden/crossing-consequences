import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonalArc
import Tablet.FinitePolygonalSet
import Tablet.CyclicCurvePresentation

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicCurvePresentation]
lemma FinitePolygonalSetCyclicCurvePresentation
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier) :
    Nonempty (CyclicCurvePresentation J K) := by
-- BODY
  sorry
