import Tablet.ComplementComponent
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.PolygonalArc
import Tablet.PolygonalPath
import Tablet.PolygonallyPathConnected

open Classical
noncomputable section

-- [TABLET NODE: IsolatedBranchComponentBypass]
lemma IsolatedBranchComponentBypass
    (U C Forbidden : Set (EuclideanSpace ℝ (Fin 2)))
    (a b : EuclideanSpace ℝ (Fin 2)) :
    a ≠ b →
      IsOpen U →
        ComplementComponent Uᶜ C →
          a ∈ C →
            b ∈ C →
              U ∩ Forbidden =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                ∃ Γ : PolygonalArc,
                  Γ.source = a ∧
                    Γ.target = b ∧
                      Γ.carrier ⊆ U ∧
                        Γ.relativeInterior ∩ Forbidden =
                          (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
-- BODY
  sorry
