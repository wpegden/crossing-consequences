import Tablet.StraightSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointUnitChordMultiplePointControl]
lemma EndpointUnitChordMultiplePointControl {ι : Type*} [Fintype ι]
    (a b : ι → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i, dist (a i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hb : ∀ i, dist (b i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hdistinct : Function.Injective (fun x : ι ⊕ ι => Sum.elim a b x)) :
    let triplePoints : Set (EuclideanSpace ℝ (Fin 2)) :=
      {p | p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        ∃ i j k : ι,
          i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
            p ∈ openSegment ℝ (a i) (b i) ∧
              p ∈ openSegment ℝ (a j) (b j) ∧
                p ∈ openSegment ℝ (a k) (b k)}
    triplePoints.Finite ∧
      (∀ i, a i ≠ b i) ∧
        (∀ ⦃i j : ι⦄,
          i ≠ j →
            ¬ ∃ p q : EuclideanSpace ℝ (Fin 2),
              p ≠ q ∧
                segment ℝ p q ⊆
                  segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)) ∧
          (∀ ⦃i j : ι⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
            i ≠ j →
              p ∈ openSegment ℝ (a i) (b i) →
                p ∈ openSegment ℝ (a j) (b j) →
                  q ∈ openSegment ℝ (a i) (b i) →
                    q ∈ openSegment ℝ (a j) (b j) →
                      p = q) ∧
            (∀ ⦃i j : ι⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
              i ≠ j →
                p ∈ openSegment ℝ (a i) (b i) →
                  p ∈ openSegment ℝ (a j) (b j) →
                    ¬ ∃ t : ℝ, b j - a j = t • (b i - a i)) := by
-- BODY
  sorry

