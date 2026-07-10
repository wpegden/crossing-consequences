import Mathlib.Tactic
import Tablet.PlanarClockwiseSweptTwoRayEndpointConesInSector
import Tablet.PlanarRot90CoefficientUniqueness
import Tablet.PlanarRot90Decomposition
import Tablet.PlanarRot90Norm
import Tablet.PlanarRot90Orthogonal
import Tablet.PlanarSlitDiskEndpointConesAvoidRay

open Classical
noncomputable section

-- [TABLET NODE: PlanarRot90ClockwiseWedgeRayPartition]
lemma PlanarRot90ClockwiseWedgeRayPartition {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι]
    (p : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin 2))
    (θ : ι → ℝ)
    (clockwiseNext : Equiv.Perm ι)
    (clockwiseTurn : ι → ι → ℝ)
    (hρ : 0 < ρ)
    (hu : ∀ i : ι, u i ≠ 0)
    (hposRayDistinct :
      ∀ {i j : ι}, (∃ t : ℝ, 0 < t ∧ u j = t • u i) → i = j)
    (hθ_mem : ∀ i : ι, 0 ≤ θ i ∧ θ i < 2 * Real.pi)
    (hθ_inj : Function.Injective θ)
    (hθ_ray :
      ∀ i : ι, ∃ r : ℝ, 0 < r ∧
        u i =
          r • WithLp.toLp 2
            (fun k : Fin 2 =>
              if k = 0 then Real.cos (θ i) else Real.sin (θ i)))
    (hturn_eq : ∀ i j : ι,
      clockwiseTurn i j =
        if j = i then 2 * Real.pi
        else if θ j < θ i then θ i - θ j
        else θ i - θ j + 2 * Real.pi)
    (hfixed_singleton :
      ∀ i : ι, clockwiseNext i = i ↔ ∀ j : ι, j = i)
    (hangleGapEmpty :
      ∀ i : ι, ∀ α : ℝ,
        0 ≤ α → α < 2 * Real.pi →
          0 <
            (if α = θ i then 2 * Real.pi
             else if α < θ i then θ i - α
             else θ i - α + 2 * Real.pi) →
          (if α = θ i then 2 * Real.pi
           else if α < θ i then θ i - α
           else θ i - α + 2 * Real.pi) <
            clockwiseTurn i (clockwiseNext i) →
          ∀ j : ι, θ j ≠ α)
    (hangleGapCover :
      ∀ α : ℝ,
        0 ≤ α → α < 2 * Real.pi →
          (∀ j : ι, θ j ≠ α) →
            ∃ i : ι,
              0 <
                (if α = θ i then 2 * Real.pi
                 else if α < θ i then θ i - α
                 else θ i - α + 2 * Real.pi) ∧
              (if α = θ i then 2 * Real.pi
               else if α < θ i then θ i - α
               else θ i - α + 2 * Real.pi) <
                clockwiseTurn i (clockwiseNext i)) :
    ∃ sector : ι → Set (EuclideanSpace ℝ (Fin 2)),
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
  sorry
