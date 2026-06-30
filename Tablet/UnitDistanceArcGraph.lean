import Tablet.CrossingNumber
import Tablet.PolygonalReplacementForGeometricArcs
import Tablet.UnitCircle
import Tablet.UnitCircleIncidenceCount
import Tablet.UnitCircleIncidenceDoubleCount
import Tablet.UnitCirclesIntersectionsAtMostTwo
import Tablet.unitDist

open Classical
open scoped Real
noncomputable section

-- [TABLET NODE: UnitDistanceArcGraph]
lemma UnitDistanceArcGraph (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ G : SimpleGraph P, ∃ (_ : Fintype G.edgeSet),
      (unitDist P : ℝ) - (P.card : ℝ) ≤ (G.edgeFinset.card : ℝ) ∧
        (CrossingNumber G : ℝ) ≤ 2 * (P.card : ℝ) ^ 2 := by
-- BODY
  sorry
