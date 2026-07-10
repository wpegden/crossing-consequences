import Tablet.ComplementComponent
import Tablet.ComplementComponentGeneratedByPoint
import Tablet.FinitePolygonalSet
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetComplementComponents]
lemma FinitePolygonalSetComplementComponents (K : FinitePolygonalSet) :
    ∃ Face : Type, ∃ _ : Fintype Face,
      ∃ faceSet : Face → Set (EuclideanSpace ℝ (Fin 2)),
        (∀ F : Face, ComplementComponent K.carrier (faceSet F)) ∧
          (∀ C : Set (EuclideanSpace ℝ (Fin 2)),
            ComplementComponent K.carrier C → ∃! F : Face, faceSet F = C) ∧
          (∀ p : EuclideanSpace ℝ (Fin 2),
            p ∈ K.carrierᶜ → ∃! F : Face, p ∈ faceSet F) := by
-- BODY
  have component_package := ComplementComponentGeneratedByPoint K.carrier
  sorry
