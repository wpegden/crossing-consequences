import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: LineIncidences]
noncomputable def LineIncidences
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))) : ℕ :=
-- BODY
  ((P.product L).filter (fun pℓ => pℓ.1 ∈ pℓ.2)).card
