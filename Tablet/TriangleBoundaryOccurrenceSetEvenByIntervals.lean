import Tablet.CyclicPresentationTriangleGeneralPosition
import Tablet.TriangleBoundaryCyclicIntersectionOccurrenceSet

open Classical
noncomputable section

-- [TABLET NODE: TriangleBoundaryOccurrenceSetEvenByIntervals]
lemma TriangleBoundaryOccurrenceSetEvenByIntervals
    {J : SimpleClosedPolygonalCurve} {K : FinitePolygonalSet}
    (R : CyclicCurvePresentation J K)
    (z a b : EuclideanSpace ℝ (Fin 2))
    (hza : z ≠ a) (hab : a ≠ b) (hbz : b ≠ z)
    (hncol : ¬ ∃ c : ℝ, b - a = c • (z - a))
    (hgp : CyclicPresentationTriangleGeneralPosition R z a b) :
    Even (Set.ncard (TriangleBoundaryCyclicIntersectionOccurrenceSet R z a b)) := by
-- BODY
  sorry
