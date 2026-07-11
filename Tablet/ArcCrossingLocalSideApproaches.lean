import Tablet.PolygonalArc
import Tablet.PolygonalPath
import Tablet.PolygonallyPathConnected

open Classical
noncomputable section

-- [TABLET NODE: ArcCrossingLocalSideApproaches]
lemma ArcCrossingLocalSideApproaches
    (K : Set (EuclideanSpace ℝ (Fin 2))) (γ : PolygonalArc) (α : PolygonalPath)
    (W : Set (EuclideanSpace ℝ (Fin 2)))
    (cutBefore cutAfter :
      ∀ (i : ℕ), i + 1 < α.vertices.length →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    Set.Finite (α.carrier ∩ γ.carrier) →
      α.carrier ⊆ Kᶜ →
        α.source ∈ (K ∪ γ.carrier)ᶜ →
          α.target ∈ (K ∪ γ.carrier)ᶜ →
            W ⊆ (K ∪ γ.carrier)ᶜ →
              PolygonallyPathConnected W →
                (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                    (x : EuclideanSpace ℝ (Fin 2)),
                    x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                      x ∈ γ.carrier →
                        cutBefore i hi x ∈ openSegment ℝ α.vertices[i] x ∧
                          cutAfter i hi x ∈ openSegment ℝ x α.vertices[i + 1] ∧
                            cutBefore i hi x ∈ W ∧
                              cutAfter i hi x ∈ W ∧
                                segment ℝ (cutBefore i hi x) (cutAfter i hi x) ∩
                                    γ.carrier =
                                  {x}) →
                  (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                      (x y : EuclideanSpace ℝ (Fin 2)),
                      x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                        y ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] →
                          x ∈ γ.carrier →
                            y ∈ γ.carrier →
                              x ≠ y →
                                Disjoint
                                  (segment ℝ (cutBefore i hi x) (cutAfter i hi x))
                                  (segment ℝ (cutBefore i hi y) (cutAfter i hi y))) →
                    (∀ (i : ℕ) (hi : i + 1 < α.vertices.length)
                        (y : EuclideanSpace ℝ (Fin 2)),
                        y ∈ segment ℝ α.vertices[i] α.vertices[i + 1] →
                          y ∈ γ.carrier →
                            ∃ x : EuclideanSpace ℝ (Fin 2),
                              x ∈ openSegment ℝ α.vertices[i] α.vertices[i + 1] ∧
                                x ∈ γ.carrier ∧
                                  y ∈ segment ℝ (cutBefore i hi x) (cutAfter i hi x)) →
                      ∃ α' : PolygonalPath,
                        α'.source = α.source ∧
                          α'.target = α.target ∧
                            α'.carrier ⊆ (K ∪ γ.carrier)ᶜ := by
-- BODY
  sorry
