import Tablet.EndpointUnitChordMultiplePointControl

open Classical
noncomputable section

-- [TABLET NODE: EndpointUnitMultiplePointDisks]
lemma EndpointUnitMultiplePointDisks {ι : Type*} [Fintype ι]
    (a b : ι → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i, dist (a i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hb : ∀ i, dist (b i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hdistinct : Function.Injective (fun x : ι ⊕ ι => Sum.elim a b x)) :
    ∃ T : Finset (EuclideanSpace ℝ (Fin 2)),
      ∃ r : EuclideanSpace ℝ (Fin 2) → ℝ,
        (∀ z, z ∈ T ↔
          z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
            ∃ i j k : ι,
              i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
                z ∈ openSegment ℝ (a i) (b i) ∧
                  z ∈ openSegment ℝ (a j) (b j) ∧
                    z ∈ openSegment ℝ (a k) (b k)) ∧
          (∀ z ∈ T, 0 < r z) ∧
            (∀ z ∈ T,
              Metric.closedBall z (r z) ⊆
                Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
              (∀ ⦃z w : EuclideanSpace ℝ (Fin 2)⦄,
                z ∈ T → w ∈ T → z ≠ w →
                  Disjoint (Metric.closedBall z (r z)) (Metric.closedBall w (r w))) ∧
                (∀ ⦃z : EuclideanSpace ℝ (Fin 2)⦄,
                  z ∈ T → ∀ i,
                    z ∉ segment ℝ (a i) (b i) →
                      Disjoint (Metric.closedBall z (r z)) (segment ℝ (a i) (b i))) ∧
                  (∀ ⦃z y : EuclideanSpace ℝ (Fin 2)⦄,
                    z ∈ T →
                      y ∈ Metric.closedBall z (r z) →
                        (∃ i j : ι,
                          i ≠ j ∧
                            y ∈ segment ℝ (a i) (b i) ∧
                              y ∈ segment ℝ (a j) (b j)) →
                          y = z) ∧
                    (∀ ⦃z : EuclideanSpace ℝ (Fin 2)⦄,
                      z ∈ T → ∀ i,
                        z ∈ openSegment ℝ (a i) (b i) →
                          ∃ u v : EuclideanSpace ℝ (Fin 2),
                            u ∈ Metric.sphere z (r z) ∧
                              v ∈ Metric.sphere z (r z) ∧
                                u ∈ segment ℝ (a i) (b i) ∧
                                  v ∈ segment ℝ (a i) (b i) ∧
                                    z ∈ openSegment ℝ u v ∧
                                      Metric.closedBall z (r z) ∩
                                          segment ℝ (a i) (b i) =
                                        segment ℝ u v) := by
-- BODY
  sorry

