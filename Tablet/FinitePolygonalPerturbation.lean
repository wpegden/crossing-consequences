import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalPerturbation]
lemma FinitePolygonalPerturbation (U : Set (EuclideanSpace ℝ (Fin 2)))
    (S : Finset (Set (EuclideanSpace ℝ (Fin 2)))) :
    U.Nonempty → ∃ p : EuclideanSpace ℝ (Fin 2), p ∈ U := by
-- BODY
  sorry
