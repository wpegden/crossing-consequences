import Tablet.JordanLocalSideData
import Tablet.PolygonalSideStrips
import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonalArc
import Tablet.SimpleClosedCurveAsFinitePolygonalSet
import Tablet.FinitePolygonalSet
import Tablet.JordanExteriorLocalSideUnbounded

open Classical
noncomputable section

-- [TABLET NODE: JordanGenericRayReachesLocalSide]
lemma JordanGenericRayReachesLocalSide
    (J : SimpleClosedPolygonalCurve) (S : JordanLocalSideData J)
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ J.carrierᶜ) :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ C ⊆ J.carrierᶜ ∧ IsConnected C ∧ p ∈ C ∧
        ((C ∩ S.leftRegion).Nonempty ∨ (C ∩ S.rightRegion).Nonempty) := by
-- BODY
  sorry
