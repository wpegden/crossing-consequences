import Tablet.IsAffineLine
import Tablet.LineIncidences
import Tablet.GeometricArcDrawing

open Classical
noncomputable section

-- [TABLET NODE: PointLineConsecutivePairDrawing]
lemma PointLineConsecutivePairDrawing
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : Finset {ℓ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) // IsAffineLine ℓ}) :
    ∃ (G : SimpleGraph P), ∃ (_ : Fintype G.edgeSet),
      ∃ D : GeometricArcDrawing G, ∃ ell : ℕ,
        ell ≤ L.card ∧
          LineIncidences P L = G.edgeFinset.card + ell ∧
            D.localPairCount ≤ ell ^ 2 := by
-- BODY
  sorry
