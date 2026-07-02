import Tablet.GeometricArcDrawing
import Tablet.EndpointPairMultiplicitySimpleGraph
import Tablet.UnitCircle
import Tablet.UnitCircleIncidenceCount
import Tablet.UnitCircleIncidenceDoubleCount
import Tablet.UnitCircleRetainedIncidenceLowerBound
import Tablet.UnitCirclesIntersectionsAtMostTwo
import Tablet.unitDist

open Classical
open scoped Real
noncomputable section

-- [TABLET NODE: UnitDistanceArcSelectionDrawing]
lemma UnitDistanceArcSelectionDrawing (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ G : SimpleGraph P, ∃ (_ : Fintype G.edgeSet), ∃ D : GeometricArcDrawing G,
      (unitDist P : ℝ) - (P.card : ℝ) ≤ (G.edgeFinset.card : ℝ) ∧
        (D.localPairCount : ℝ) ≤ 2 * (P.card : ℝ) ^ 2 := by
-- BODY
  have hretained := UnitCircleRetainedIncidenceLowerBound P
  sorry
