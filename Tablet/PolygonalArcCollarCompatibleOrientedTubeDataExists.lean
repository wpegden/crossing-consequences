import Tablet.PolygonalArcCollarCompatibleOrientedTubeData
import Tablet.PolygonalArcAdjacentOutwardDirectionsNotSameRay
import Tablet.PlanarRot90ConeAvoidsRay
import Tablet.PlanarRot90SameSideConesDisjoint
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarCompatibleOrientedTubeDataExists]
lemma PolygonalArcCollarCompatibleOrientedTubeDataExists (γ : PolygonalArc) {η : ℝ}
    (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments) :
    Nonempty
      (PolygonalArcCollarCompatibleOrientedTubeData γ controlRadii middleSegments
        forbiddenMargins) := by
-- BODY
  have segmentEndpoints_ne :
      ∀ (j : ℕ) (hj : j + 1 < γ.vertices.length),
        γ.vertices[j] ≠ γ.vertices[j + 1] := by
    intro j hj
    have hdist_pos : 0 < dist γ.vertices[j] γ.vertices[j + 1] := by
      have hsum := controlRadii.adjacent_radii_sum_lt (j := j) hj
      have hleft :=
        controlRadii.radius_pos ⟨j, Nat.lt_of_succ_lt hj⟩
      have hright := controlRadii.radius_pos ⟨j + 1, hj⟩
      nlinarith
    exact dist_pos.mp hdist_pos
  have forwardDirection_ne_zero :
      ∀ (j : ℕ) (hj : j + 1 < γ.vertices.length),
        γ.vertices[j + 1] - γ.vertices[j] ≠ 0 := by
    intro j hj
    exact sub_ne_zero.mpr (segmentEndpoints_ne j hj).symm
  have backwardDirection_ne_zero :
      ∀ (j : ℕ) (hj : j + 1 < γ.vertices.length),
        γ.vertices[j] - γ.vertices[j + 1] ≠ 0 := by
    intro j hj
    exact sub_ne_zero.mpr (segmentEndpoints_ne j hj)
  have initialConeAvoidsPreviousRay :
      ∀ (j : ℕ) (hj : j + 1 < γ.vertices.length) (hprev : 0 < j),
        ∃ κ : ℝ, 0 < κ ∧
          ∀ c t s : ℝ, 0 ≤ c → 0 < t → s ≠ 0 → |s| < κ * t →
            c • (γ.vertices[j - 1] - γ.vertices[j]) ≠
              t • (γ.vertices[j + 1] - γ.vertices[j]) +
                s • PlanarRot90 (γ.vertices[j + 1] - γ.vertices[j]) := by
    intro j hj hprev
    exact
      PlanarRot90ConeAvoidsRay
        (d := γ.vertices[j + 1] - γ.vertices[j])
        (v := γ.vertices[j - 1] - γ.vertices[j])
        (forwardDirection_ne_zero j hj)
        (PolygonalArcAdjacentOutwardDirectionsNotSameRay γ hprev hj).1
  have terminalConeAvoidsNextRay :
      ∀ (j : ℕ) (hj : j + 1 < γ.vertices.length)
        (hnext : (j + 1) + 1 < γ.vertices.length),
          ∃ κ : ℝ, 0 < κ ∧
            ∀ c t s : ℝ, 0 ≤ c → 0 < t → s ≠ 0 → |s| < κ * t →
              c • (γ.vertices[j + 2] - γ.vertices[j + 1]) ≠
                t • (γ.vertices[j] - γ.vertices[j + 1]) +
                  s • PlanarRot90 (γ.vertices[j] - γ.vertices[j + 1]) := by
    intro j hj hnext
    have hnot :
        ¬ ∃ a : ℝ, 0 < a ∧
          γ.vertices[j + 2] - γ.vertices[j + 1] =
            a • (γ.vertices[j] - γ.vertices[j + 1]) := by
      simpa [Nat.add_assoc] using
        (PolygonalArcAdjacentOutwardDirectionsNotSameRay γ
          (i := j + 1) (Nat.succ_pos j) hnext).2
    exact
      PlanarRot90ConeAvoidsRay
        (d := γ.vertices[j] - γ.vertices[j + 1])
        (v := γ.vertices[j + 2] - γ.vertices[j + 1])
        (backwardDirection_ne_zero j hj) hnot
  have successiveOutwardConesDisjoint :
      ∀ (j : ℕ) (hj : j + 1 < γ.vertices.length)
        (hnext : (j + 1) + 1 < γ.vertices.length),
          ∃ κ : ℝ, 0 < κ ∧
            ∀ a c b r : ℝ, 0 < a → 0 < c → 0 < b * r →
              |b| < κ * a → |r| < κ * c →
                a • (γ.vertices[j] - γ.vertices[j + 1]) +
                    b • PlanarRot90 (γ.vertices[j] - γ.vertices[j + 1]) ≠
                  c • (γ.vertices[j + 2] - γ.vertices[j + 1]) +
                    r • PlanarRot90 (γ.vertices[j + 2] - γ.vertices[j + 1]) := by
    intro j hj hnext
    have hnot :
        ¬ ∃ A : ℝ, 0 < A ∧
          γ.vertices[j + 2] - γ.vertices[j + 1] =
            A • (γ.vertices[j] - γ.vertices[j + 1]) := by
      simpa [Nat.add_assoc] using
        (PolygonalArcAdjacentOutwardDirectionsNotSameRay γ
          (i := j + 1) (Nat.succ_pos j) hnext).2
    exact
      PlanarRot90SameSideConesDisjoint
        (u := γ.vertices[j] - γ.vertices[j + 1])
        (d := γ.vertices[j + 2] - γ.vertices[j + 1])
        (backwardDirection_ne_zero j hj)
        (forwardDirection_ne_zero (j + 1) hnext) hnot
  sorry
