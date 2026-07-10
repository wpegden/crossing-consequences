import Mathlib.Tactic
import Tablet.FiniteCyclicAngleSuccessor
import Tablet.PlanarClockwiseSweptTwoRayEndpointConesInSector
import Tablet.PlanarRot90ClockwiseWedgeRayPartition
import Tablet.PlanarRot90CoefficientUniqueness
import Tablet.PlanarRot90Decomposition
import Tablet.PlanarRot90Norm
import Tablet.PlanarRot90Orthogonal
import Tablet.PlanarSlitDiskEndpointConesAvoidRay

open Classical
noncomputable section

-- [TABLET NODE: FinitePlanarClockwiseSuccessorSectors]
lemma FinitePlanarClockwiseSuccessorSectors {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι]
    (p : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin 2))
    (hρ : 0 < ρ)
    (hu : ∀ i : ι, u i ≠ 0)
    (hposRayDistinct :
      ∀ {i j : ι}, (∃ t : ℝ, 0 < t ∧ u j = t • u i) → i = j) :
    ∃ clockwiseNext : Equiv.Perm ι,
      ∃ fullClockwiseTurn : ℝ,
      ∃ clockwiseTurn : ι → ι → ℝ,
      ∃ sector : ι → Set (EuclideanSpace ℝ (Fin 2)),
        fullClockwiseTurn = 2 * Real.pi ∧
        0 < fullClockwiseTurn ∧
        (∀ i j : ι, 0 < clockwiseTurn i j) ∧
        (∀ i j : ι, clockwiseTurn i j ≤ fullClockwiseTurn) ∧
        (∀ i j : ι, clockwiseTurn i j = fullClockwiseTurn ↔ j = i) ∧
        (∀ i j : ι, j ≠ i →
          clockwiseTurn i (clockwiseNext i) ≤ clockwiseTurn i j) ∧
        (∀ i : ι, clockwiseNext i = i ↔ ∀ j : ι, j = i) ∧
        (∀ i : ι,
          if h : clockwiseNext i = i then
            sector i =
              Metric.ball p ρ \
                ({q | ∃ t : ℝ, 0 < t ∧ q = p + t • u i} ∪
                  ({p} : Set (EuclideanSpace ℝ (Fin 2))))
          else
            ∃ c s : ℝ,
              (s ≠ 0 ∨ c < 0) ∧
              u (clockwiseNext i) = c • u i - s • PlanarRot90 (u i) ∧
              sector i =
                (let base : EuclideanSpace ℝ (Fin 2) := u i
                 let baseChart : EuclideanSpace ℝ (Fin 2) →
                    EuclideanSpace ℝ (Fin 2) :=
                  fun z => p + z 0 • base + z 1 • PlanarRot90 base
                 if 0 < s then
                   baseChart ''
                    {z : EuclideanSpace ℝ (Fin 2) |
                      z 0 ^ 2 + z 1 ^ 2 < (ρ / ‖base‖) ^ 2 ∧
                      z 1 < 0 ∧ 0 < c * z 1 + s * z 0}
                 else if s < 0 then
                   baseChart ''
                    {z : EuclideanSpace ℝ (Fin 2) |
                      z 0 ^ 2 + z 1 ^ 2 < (ρ / ‖base‖) ^ 2 ∧
                      (z 1 < 0 ∨ 0 < c * z 1 + s * z 0)}
                 else
                   baseChart ''
                    {z : EuclideanSpace ℝ (Fin 2) |
                      z 0 ^ 2 + z 1 ^ 2 < (ρ / ‖base‖) ^ 2 ∧
                      z 1 < 0})) ∧
        (∀ i : ι, IsOpen (sector i) ∧ IsConnected (sector i)) ∧
        (∀ i : ι, sector i ⊆ Metric.ball p ρ) ∧
        (∀ i j : ι,
          Disjoint (sector i)
            {q | ∃ t : ℝ, 0 < t ∧ q = p + t • u j}) ∧
        (∀ q : EuclideanSpace ℝ (Fin 2),
          q ∈ Metric.ball p ρ →
            q ≠ p →
              (∀ i : ι,
                q ∉ {x | ∃ t : ℝ, 0 < t ∧ x = p + t • u i}) →
                ∃ i : ι, q ∈ sector i) := by
-- BODY
  -- The proof now factors through `FiniteCyclicAngleSuccessor` for the real
  -- first-after-clockwise successor and
  -- `PlanarRot90ClockwiseWedgeRayPartition` for the analytic sector model.
  sorry
