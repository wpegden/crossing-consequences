import Tablet.PlanarRot90CoefficientUniqueness
import Tablet.PlanarRot90Norm
import Tablet.PlanarRot90Orthogonal

open Classical
noncomputable section

-- [TABLET NODE: PlanarSlitDiskEndpointConesAvoidRay]
lemma PlanarSlitDiskEndpointConesAvoidRay
    (p base : EuclideanSpace ℝ (Fin 2)) (rho : ℝ)
    (hrho : 0 < rho) (hbase : base ≠ 0) :
    let ray : Set (EuclideanSpace ℝ (Fin 2)) :=
      {q | ∃ t : ℝ, 0 < t ∧ q = p + t • base}
    let slit : Set (EuclideanSpace ℝ (Fin 2)) :=
      Metric.ball p rho \ (ray ∪ ({p} : Set (EuclideanSpace ℝ (Fin 2))))
    let chart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z => p + z 0 • base + z 1 • PlanarRot90 base
    IsOpen slit ∧ IsConnected slit ∧
      ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
        chart ''
            {z | 0 < z 0 ∧ z 0 ^ 2 + z 1 ^ 2 < (r / ‖base‖) ^ 2 ∧
              -K * z 0 < z 1 ∧ z 1 < 0} ⊆ slit ∧
          chart ''
            {z | 0 < z 0 ∧ z 0 ^ 2 + z 1 ^ 2 < (r / ‖base‖) ^ 2 ∧
              0 < z 1 ∧ z 1 < K * z 0} ⊆ slit := by
-- BODY
  sorry
