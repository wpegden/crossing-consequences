import Tablet.FinitePolygonalSetCyclicTraversalCuts
import Tablet.FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo
import Tablet.FinitePolygonalSetCyclicListedPointOnElementarySegment
import Tablet.FiniteElementarySegmentCutParameterList
import Tablet.FinitePolygonalSetCyclicElementarySegmentCutList
import Tablet.SimpleClosedPolygonalCurveEdgeArcTraversalList
import Tablet.FinitePolygonalSetCyclicElementarySegmentOccurrenceFamily
import Tablet.FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton
import Tablet.FinitePolygonalSetCyclicGlobalPieceStreamEnumeration
import Tablet.FinitePolygonalSetCyclicGlobalPieceStreamTransitionStep
import Tablet.FinitePolygonalSetCyclicUnnormalizedListedPointOccurrences

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicSuccessorOrder]
lemma FinitePolygonalSetCyclicSuccessorOrder
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier) :
    Nonempty (FinitePolygonalSetCyclicTraversalCuts J K) := by
-- BODY
  sorry
