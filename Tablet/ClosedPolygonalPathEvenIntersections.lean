import Tablet.SimpleClosedPolygonalCurve
import Tablet.FinitePolygonalSet
import Tablet.PolygonalPathInGeneralPosition

open Classical
noncomputable section

-- [TABLET NODE: ClosedPolygonalPathEvenIntersections]
lemma ClosedPolygonalPathEvenIntersections
    (J : SimpleClosedPolygonalCurve) (Γ : PolygonalPath)
    (K : FinitePolygonalSet) :
    K.carrier = J.carrier →
      Γ.source = Γ.target →
        PolygonalPathInGeneralPosition Γ K →
          Even (Set.ncard (Γ.carrier ∩ J.carrier)) := by
-- BODY
  sorry
