import Tablet.FinitePolygonalSetCyclicTraversalCuts
import Tablet.FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicSuccessorOrder]
lemma FinitePolygonalSetCyclicSuccessorOrder
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier) :
    Nonempty (FinitePolygonalSetCyclicTraversalCuts J K) := by
-- BODY
  sorry
