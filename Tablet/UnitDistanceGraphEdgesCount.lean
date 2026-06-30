import Tablet.UnitDistanceGraph
import Tablet.unitDist

open Classical
noncomputable section

-- [TABLET NODE: UnitDistanceGraphEdgesCount]
lemma UnitDistanceGraphEdgesCount (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    (UnitDistanceGraph P).edgeFinset.card = unitDist P := by
-- BODY
  sorry
