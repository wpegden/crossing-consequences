import Tablet.PlanarClockwiseTwoRayEndpointConesInSector
import Tablet.PlanarRot90LinearCombination
import Tablet.PlanarRot90Norm
import Tablet.PlanarRot90Orthogonal

open Classical
noncomputable section

-- [TABLET NODE: PlanarClockwiseSweptTwoRayEndpointConesInSector]
lemma PlanarClockwiseSweptTwoRayEndpointConesInSector
    (p base other : EuclideanSpace ℝ (Fin 2)) (rho c s : ℝ)
    (hrho : 0 < rho) (hbase : base ≠ 0) (hother : other ≠ 0)
    (hnot_pos_ray : s ≠ 0 ∨ c < 0)
    (hother_eq : other = c • base - s • PlanarRot90 base) :
    let baseChart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z => p + z 0 • base + z 1 • PlanarRot90 base
    let otherChart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun z => p + z 0 • other + z 1 • PlanarRot90 other
    let sector : Set (EuclideanSpace ℝ (Fin 2)) :=
      if 0 < s then
        baseChart ''
          {z | z 0 ^ 2 + z 1 ^ 2 < (rho / ‖base‖) ^ 2 ∧
            z 1 < 0 ∧ 0 < c * z 1 + s * z 0}
      else
        if s < 0 then
          baseChart ''
            {z | z 0 ^ 2 + z 1 ^ 2 < (rho / ‖base‖) ^ 2 ∧
              (z 1 < 0 ∨ 0 < c * z 1 + s * z 0)}
        else
          baseChart ''
            {z | z 0 ^ 2 + z 1 ^ 2 < (rho / ‖base‖) ^ 2 ∧ z 1 < 0}
    IsOpen sector ∧ IsConnected sector ∧
      ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
        baseChart ''
            {z | 0 < z 0 ∧ z 0 ^ 2 + z 1 ^ 2 < (r / ‖base‖) ^ 2 ∧
              -K * z 0 < z 1 ∧ z 1 < 0} ⊆ sector ∧
          otherChart ''
            {z | 0 < z 0 ∧ z 0 ^ 2 + z 1 ^ 2 < (r / ‖other‖) ^ 2 ∧
              0 < z 1 ∧ z 1 < K * z 0} ⊆ sector := by
-- BODY
  sorry
