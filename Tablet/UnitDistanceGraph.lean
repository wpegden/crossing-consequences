import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: UnitDistanceGraph]
noncomputable def UnitDistanceGraph (P : Finset (EuclideanSpace ℝ (Fin 2))) : SimpleGraph P :=
-- BODY
  { Adj p q := dist (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2)) = 1
    symm := by
      intro p q h
      rwa [dist_comm]
    loopless := ⟨fun p h => by
      simp at h⟩ }
