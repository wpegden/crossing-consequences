import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: PolygonalJordanSeparation]
lemma PolygonalJordanSeparation (C : Set (EuclideanSpace ℝ (Fin 2))) :
    (∃ inside outside : Set (EuclideanSpace ℝ (Fin 2)),
      inside.Nonempty ∧ outside.Nonempty ∧ Disjoint inside C ∧ Disjoint outside C) := by
-- BODY
  sorry
