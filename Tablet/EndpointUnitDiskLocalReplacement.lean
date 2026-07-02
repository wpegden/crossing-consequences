import Tablet.EndpointRectangularWireReplacement

open Classical
noncomputable section

-- [TABLET NODE: EndpointUnitDiskLocalReplacement]
lemma EndpointUnitDiskLocalReplacement {ι : Type*} [Fintype ι]
    (a b : ι → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i, dist (a i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hb : ∀ i, dist (b i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hdistinct : Function.Injective (fun x : ι ⊕ ι => Sum.elim a b x))
    (z : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (hz : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hr : 0 < r)
    (hclosed :
      Metric.closedBall z r ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    let κ := {i : ι // z ∈ openSegment ℝ (a i) (b i)}
    ∃ u v : κ → EuclideanSpace ℝ (Fin 2),
      ∃ Ξ : κ → PolygonalArc,
        (∀ i : κ,
          u i ∈ Metric.sphere z r ∧
            v i ∈ Metric.sphere z r ∧
              u i ∈ openSegment ℝ (a i.1) z ∧
                v i ∈ openSegment ℝ z (b i.1) ∧
                  Metric.closedBall z r ∩ segment ℝ (a i.1) (b i.1) =
                    segment ℝ (u i) (v i)) ∧
          (∀ i : κ,
            (Ξ i).source = u i ∧
              (Ξ i).target = v i ∧
                (Ξ i).carrier ⊆ Metric.closedBall z r ∧
                  (Ξ i).relativeInterior ⊆ Metric.ball z r) ∧
            (∀ ⦃i j : κ⦄,
              i ≠ j →
                ¬ ∃ m n : ℕ,
                  ∃ (hm : m + 1 < (Ξ i).vertices.length)
                    (hn : n + 1 < (Ξ j).vertices.length),
                    ∃ p q : EuclideanSpace ℝ (Fin 2),
                      p ≠ q ∧
                        segment ℝ p q ⊆
                          segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∩
                            segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1]) ∧
              (∀ ⦃i j k : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                i ≠ j → i ≠ k → j ≠ k →
                  p ∈ (Ξ i).relativeInterior →
                    p ∈ (Ξ j).relativeInterior →
                      p ∈ (Ξ k).relativeInterior → False) ∧
                (∀ ⦃i j : κ⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                  i ≠ j →
                    p ∈ (Ξ i).relativeInterior →
                      p ∈ (Ξ j).relativeInterior →
                        ∃ m n : ℕ,
                          ∃ (hm : m + 1 < (Ξ i).vertices.length)
                            (hn : n + 1 < (Ξ j).vertices.length),
                            p ∈ segment ℝ (Ξ i).vertices[m] (Ξ i).vertices[m + 1] ∧
                              p ∈ segment ℝ (Ξ j).vertices[n] (Ξ j).vertices[n + 1] ∧
                                ¬ ∃ t : ℝ,
                                  (Ξ j).vertices[n + 1] - (Ξ j).vertices[n] =
                                    t • ((Ξ i).vertices[m + 1] - (Ξ i).vertices[m])) ∧
                  (∀ ⦃i j : κ⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
                    i ≠ j →
                      p ∈ (Ξ i).relativeInterior →
                        p ∈ (Ξ j).relativeInterior →
                          q ∈ (Ξ i).relativeInterior →
                            q ∈ (Ξ j).relativeInterior →
                              p = q) := by
-- BODY
  sorry
