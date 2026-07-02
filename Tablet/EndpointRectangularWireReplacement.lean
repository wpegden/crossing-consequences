import Tablet.PolygonalArc
import Tablet.StraightSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointRectangularWireReplacement]
lemma EndpointRectangularWireReplacement {ι : Type*} [Fintype ι]
    (ε H : ℝ) (L R : ι → EuclideanSpace ℝ (Fin 2))
    (hε : 0 < ε) (hH : 0 < H)
    (hLx : ∀ i, (L i) 0 = -ε)
    (hRx : ∀ i, (R i) 0 = ε)
    (hLy : ∀ i, |(L i) 1| < H)
    (hRy : ∀ i, |(R i) 1| < H)
    (hLinj : Function.Injective L)
    (hRinj : Function.Injective R)
    (horder : ∀ i j, (L i) 1 < (L j) 1 ↔ (R j) 1 < (R i) 1) :
    ∃ M : ι → EuclideanSpace ℝ (Fin 2),
      ∃ Γ : ι → PolygonalArc,
        (Function.Injective M) ∧
          (∀ i, (M i) 0 = 0 ∧ |(M i) 1| < H) ∧
            (∀ i j, (M i) 1 < (M j) 1 ↔ (L i) 1 < (L j) 1) ∧
              (∀ i,
                (Γ i).vertices = [L i, M i, R i] ∧
                  (Γ i).source = L i ∧
                    (Γ i).target = R i ∧
                      (Γ i).carrier ⊆
                        {p : EuclideanSpace ℝ (Fin 2) |
                          -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} ∧
                        (Γ i).relativeInterior ⊆
                          {p : EuclideanSpace ℝ (Fin 2) |
                            -ε < p 0 ∧ p 0 < ε ∧ -H < p 1 ∧ p 1 < H}) ∧
                (∀ ⦃i j : ι⦄,
                  i ≠ j →
                    ¬ ∃ m n : ℕ,
                      ∃ (hm : m + 1 < (Γ i).vertices.length)
                        (hn : n + 1 < (Γ j).vertices.length),
                        ∃ p q : EuclideanSpace ℝ (Fin 2),
                          p ≠ q ∧
                            segment ℝ p q ⊆
                              segment ℝ (Γ i).vertices[m] (Γ i).vertices[m + 1] ∩
                                segment ℝ (Γ j).vertices[n] (Γ j).vertices[n + 1]) ∧
                  (∀ ⦃i j k : ι⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                    i ≠ j → i ≠ k → j ≠ k →
                      p ∈ (Γ i).relativeInterior →
                        p ∈ (Γ j).relativeInterior →
                          p ∈ (Γ k).relativeInterior → False) ∧
                    (∀ ⦃i j : ι⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                      i ≠ j →
                        p ∈ (Γ i).relativeInterior →
                          p ∈ (Γ j).relativeInterior →
                            ∃ m n : ℕ,
                              ∃ (hm : m + 1 < (Γ i).vertices.length)
                                (hn : n + 1 < (Γ j).vertices.length),
                                p ∈ segment ℝ (Γ i).vertices[m] (Γ i).vertices[m + 1] ∧
                                  p ∈ segment ℝ (Γ j).vertices[n] (Γ j).vertices[n + 1] ∧
                                    ¬ ∃ t : ℝ,
                                      (Γ j).vertices[n + 1] - (Γ j).vertices[n] =
                                        t • ((Γ i).vertices[m + 1] -
                                          (Γ i).vertices[m])) ∧
                      (∀ ⦃i j : ι⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
                        i ≠ j →
                          p ∈ (Γ i).relativeInterior →
                            p ∈ (Γ j).relativeInterior →
                              q ∈ (Γ i).relativeInterior →
                                q ∈ (Γ j).relativeInterior →
                                  p = q) := by
-- BODY
  sorry
