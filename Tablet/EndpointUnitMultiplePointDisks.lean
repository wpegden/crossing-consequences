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
  let triplePoints : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      ∃ i j k : ι,
        i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
          p ∈ openSegment ℝ (a i) (b i) ∧
            p ∈ openSegment ℝ (a j) (b j) ∧
              p ∈ openSegment ℝ (a k) (b k)}
  have hcontrol :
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
    simpa [triplePoints] using EndpointUnitChordMultiplePointControl a b ha hb hdistinct
  rcases hcontrol with
    ⟨hfinite, hendpoint_ne, hno_shared_segment, hopen_inter_unique,
      hnonscalar_direction⟩
  let T : Finset (EuclideanSpace ℝ (Fin 2)) := hfinite.toFinset
  have hT_mem : ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ T ↔ z ∈ triplePoints := by
    intro z
    simpa [T] using (hfinite.mem_toFinset (a := z))
  have radius_exists :
      ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ T →
        ∃ R : ℝ,
          0 < R ∧
            Metric.closedBall z R ⊆
              Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
              (∀ ⦃w : EuclideanSpace ℝ (Fin 2)⦄,
                w ∈ T → z ≠ w → R < dist z w / 2) ∧
                (∀ i,
                  z ∉ segment ℝ (a i) (b i) →
                    Disjoint (Metric.closedBall z R) (segment ℝ (a i) (b i))) ∧
                  (∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄,
                    y ∈ Metric.closedBall z R →
                      (∃ i j : ι,
                        i ≠ j ∧
                          y ∈ segment ℝ (a i) (b i) ∧
                            y ∈ segment ℝ (a j) (b j)) →
                        y = z) ∧
                    (∀ i,
                      z ∈ openSegment ℝ (a i) (b i) →
                        ∃ u v : EuclideanSpace ℝ (Fin 2),
                          u ∈ Metric.sphere z R ∧
                            v ∈ Metric.sphere z R ∧
                              u ∈ segment ℝ (a i) (b i) ∧
                                v ∈ segment ℝ (a i) (b i) ∧
                                  z ∈ openSegment ℝ u v ∧
                                    Metric.closedBall z R ∩
                                        segment ℝ (a i) (b i) =
                                      segment ℝ u v) := by
    intro z hz
    have hz_triple : z ∈ triplePoints := (hT_mem z).mp hz
    have hz_ball : z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := hz_triple.1
    -- The remaining geometric work is the finite minimum construction described
    -- in the paper proof: shrink below the boundary distance, all other
    -- triple-point distances, all nonincident chord distances, all other
    -- two-chord intersection distances, and all incident endpoint distances.
    sorry
  let r : EuclideanSpace ℝ (Fin 2) → ℝ := fun z =>
    if hz : z ∈ T then Classical.choose (radius_exists z hz) else 1
  have r_spec :
      ∀ z : EuclideanSpace ℝ (Fin 2), ∀ hz : z ∈ T,
        0 < r z ∧
          Metric.closedBall z (r z) ⊆
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
            (∀ ⦃w : EuclideanSpace ℝ (Fin 2)⦄,
              w ∈ T → z ≠ w → r z < dist z w / 2) ∧
              (∀ i,
                z ∉ segment ℝ (a i) (b i) →
                  Disjoint (Metric.closedBall z (r z)) (segment ℝ (a i) (b i))) ∧
                (∀ ⦃y : EuclideanSpace ℝ (Fin 2)⦄,
                  y ∈ Metric.closedBall z (r z) →
                    (∃ i j : ι,
                      i ≠ j ∧
                        y ∈ segment ℝ (a i) (b i) ∧
                          y ∈ segment ℝ (a j) (b j)) →
                      y = z) ∧
                  (∀ i,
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
    intro z hz
    dsimp [r]
    simpa [hz] using Classical.choose_spec (radius_exists z hz)
  refine ⟨T, r, ?_⟩
  constructor
  · intro z
    exact hT_mem z
  constructor
  · intro z hz
    exact (r_spec z hz).1
  constructor
  · intro z hz
    exact (r_spec z hz).2.1
  constructor
  · intro z w hz hw hzw
    rw [Set.disjoint_left]
    intro y hyz hyw
    have hz_spec := r_spec z hz
    have hw_spec := r_spec w hw
    have hz_lt : r z < dist z w / 2 := hz_spec.2.2.1 hw hzw
    have hw_lt : r w < dist w z / 2 := hw_spec.2.2.1 hz hzw.symm
    have hyz_dist : dist z y ≤ r z := by
      simpa [Metric.mem_closedBall, dist_comm] using hyz
    have hyw_dist : dist y w ≤ r w := by
      simpa [Metric.mem_closedBall] using hyw
    have htri : dist z w ≤ dist z y + dist y w := dist_triangle z y w
    have hsum_lt : dist z y + dist y w < dist z w := by
      calc
        dist z y + dist y w ≤ r z + r w := add_le_add hyz_dist hyw_dist
        _ < dist z w / 2 + dist w z / 2 := add_lt_add hz_lt hw_lt
        _ = dist z w := by
          rw [dist_comm w z]
          ring
    exact (not_lt_of_ge htri) hsum_lt
  constructor
  · intro z hz i hzi
    exact (r_spec z hz).2.2.2.1 i hzi
  constructor
  · intro z y hz hy htwo
    exact (r_spec z hz).2.2.2.2.1 hy htwo
  · intro z hz i hzi
    exact (r_spec z hz).2.2.2.2.2 i hzi
