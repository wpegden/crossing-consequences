import Tablet.CyclicPresentationTriangleGeneralPosition
import Tablet.TriangleBoundaryCyclicIntersectionMultiplicity
import Tablet.TriangleBoundaryCyclicIntersectionOccurrenceSet

open Classical
noncomputable section

-- [TABLET NODE: TriangleBoundaryMultiplicityEqualsOccurrenceNcard]
lemma TriangleBoundaryMultiplicityEqualsOccurrenceNcard
    {J : SimpleClosedPolygonalCurve} {K : FinitePolygonalSet}
    (R : CyclicCurvePresentation J K)
    (z a b : EuclideanSpace ℝ (Fin 2))
    (hgp : CyclicPresentationTriangleGeneralPosition R z a b) :
    TriangleBoundaryCyclicIntersectionMultiplicity R z a b =
      Set.ncard (TriangleBoundaryCyclicIntersectionOccurrenceSet R z a b) := by
-- BODY
  sorry
