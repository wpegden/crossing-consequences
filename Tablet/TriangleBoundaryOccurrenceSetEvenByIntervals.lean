import Tablet.CyclicPresentationTriangleGeneralPosition
import Tablet.CyclicToggleWeightSumEven
import Tablet.TriangleBoundaryCyclicIntersectionOccurrenceSet
import Tablet.TriangleBoundaryMultiplicityEqualsOccurrenceNcard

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
  let V := {p : EuclideanSpace ℝ (Fin 2) // p ∈ R.vertices}
  let triangleInterior : Set (EuclideanSpace ℝ (Fin 2)) :=
    convexHull ℝ ({z, a, b} : Set (EuclideanSpace ℝ (Fin 2))) \
      (segment ℝ z a ∪ segment ℝ a b ∪ segment ℝ b z)
  let inside : V → Bool := fun p => decide (p.1 ∈ triangleInterior)
  let edgeBoundaryCount : V → ℕ := fun p =>
    Set.ncard (openSegment ℝ p.1 (R.successor p).1 ∩ openSegment ℝ z a) +
      Set.ncard (openSegment ℝ p.1 (R.successor p).1 ∩ openSegment ℝ a b) +
        Set.ncard (openSegment ℝ p.1 (R.successor p).1 ∩ openSegment ℝ b z)
  have hlocal :
      ∀ p : V, Odd (edgeBoundaryCount p) ↔ inside p ≠ inside (R.successor p) := by
    intro p
    -- Remaining geometric step: a single successor segment crosses the triangle
    -- boundary oddly exactly when its endpoints lie on opposite sides of the
    -- triangle interior.
    sorry
  rw [← TriangleBoundaryMultiplicityEqualsOccurrenceNcard R z a b hgp]
  rw [TriangleBoundaryCyclicIntersectionMultiplicity]
  change Even (R.vertices.attach.sum fun p : V => edgeBoundaryCount p)
  rw [Finset.attach_eq_univ]
  exact CyclicToggleWeightSumEven R.successor inside edgeBoundaryCount hlocal
