import Tablet.EndpointUnitChordMultiplePointControl
import Tablet.EndpointUnitDiskChordCenterParameterList
import Tablet.EndpointUnitDiskLocalPieceMeetsOnlyIncidentChord
import Tablet.EndpointUnitDiskLocalPiecesSameCenter
import Tablet.EndpointUnitDiskTriplePointInChosenDisk
import Tablet.EndpointUnitMultiplePointDisks

open Classical
noncomputable section

-- [TABLET NODE: EndpointUnitDiskAssemblyFromLocalReplacements]
lemma EndpointUnitDiskAssemblyFromLocalReplacements {ι : Type*} [Fintype ι]
    (a b : ι → EuclideanSpace ℝ (Fin 2))
    (ha : ∀ i, dist (a i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hb : ∀ i, dist (b i) (0 : EuclideanSpace ℝ (Fin 2)) = 1)
    (hdistinct : Function.Injective (fun x : ι ⊕ ι => Sum.elim a b x))
    (T : Finset (EuclideanSpace ℝ (Fin 2)))
    (r : EuclideanSpace ℝ (Fin 2) → ℝ)
    (hT : ∀ z, z ∈ T ↔
      z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
        ∃ i j k : ι,
          i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
            z ∈ openSegment ℝ (a i) (b i) ∧
              z ∈ openSegment ℝ (a j) (b j) ∧
                z ∈ openSegment ℝ (a k) (b k))
    (hrpos : ∀ z ∈ T, 0 < r z)
    (hclosed : ∀ z ∈ T,
      Metric.closedBall z (r z) ⊆
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (hdisjoint : ∀ ⦃z w : EuclideanSpace ℝ (Fin 2)⦄,
      z ∈ T → w ∈ T → z ≠ w →
        Disjoint (Metric.closedBall z (r z)) (Metric.closedBall w (r w)))
    (hmiss : ∀ ⦃z : EuclideanSpace ℝ (Fin 2)⦄,
      z ∈ T → ∀ i,
        z ∉ segment ℝ (a i) (b i) →
          Disjoint (Metric.closedBall z (r z)) (segment ℝ (a i) (b i)))
    (hpairOnly : ∀ ⦃z y : EuclideanSpace ℝ (Fin 2)⦄,
      z ∈ T →
        y ∈ Metric.closedBall z (r z) →
          (∃ i j : ι,
            i ≠ j ∧
              y ∈ segment ℝ (a i) (b i) ∧
                y ∈ segment ℝ (a j) (b j)) →
            y = z)
    (hlocal : ∀ z, z ∈ T →
      let κ := {i : ι // z ∈ openSegment ℝ (a i) (b i)}
      ∃ u v : κ → EuclideanSpace ℝ (Fin 2),
        ∃ Ξ : κ → PolygonalArc,
          (∀ i : κ,
            u i ∈ Metric.sphere z (r z) ∧
              v i ∈ Metric.sphere z (r z) ∧
                u i ∈ openSegment ℝ (a i.1) z ∧
                  v i ∈ openSegment ℝ z (b i.1) ∧
                    Metric.closedBall z (r z) ∩ segment ℝ (a i.1) (b i.1) =
                      segment ℝ (u i) (v i)) ∧
            (∀ i : κ,
              (Ξ i).source = u i ∧
                (Ξ i).target = v i ∧
                  (Ξ i).carrier ⊆ Metric.closedBall z (r z) ∧
                    (Ξ i).relativeInterior ⊆ Metric.ball z (r z)) ∧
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
                                      t • ((Ξ i).vertices[m + 1] -
                                        (Ξ i).vertices[m])) ∧
                    (∀ ⦃i j : κ⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
                      i ≠ j →
                        p ∈ (Ξ i).relativeInterior →
                          p ∈ (Ξ j).relativeInterior →
                            q ∈ (Ξ i).relativeInterior →
                              q ∈ (Ξ j).relativeInterior →
                                p = q)) :
    ∃ Γ : ι → PolygonalArc,
      (∀ i,
        (Γ i).source = a i ∧
          (Γ i).target = b i ∧
            (Γ i).carrier ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
              (Γ i).relativeInterior ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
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
                          t • ((Γ i).vertices[m + 1] - (Γ i).vertices[m])) ∧
      (∀ ⦃i j : ι⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
        i ≠ j →
          p ∈ (Γ i).relativeInterior →
            p ∈ (Γ j).relativeInterior →
              q ∈ (Γ i).relativeInterior →
                q ∈ (Γ j).relativeInterior →
                  p = q) := by
-- BODY
  have hchordControl :=
    @EndpointUnitChordMultiplePointControl ι _ a b ha hb hdistinct
  have hendpoint_ne : ∀ i, a i ≠ b i := hchordControl.2.1
  have hcenterParameterList :
      ∀ i,
        ∃ L : List ℝ,
          L.Nodup ∧
            L.SortedLT ∧
              (∀ t : ℝ,
                t ∈ L ↔
                  0 < t ∧ t < 1 ∧ AffineMap.lineMap (a i) (b i) t ∈ T) ∧
                (∀ t ∈ L,
                  AffineMap.lineMap (a i) (b i) t ∈ openSegment ℝ (a i) (b i)) := by
    intro i
    exact EndpointUnitDiskChordCenterParameterList (a i) (b i) (hendpoint_ne i) T
  have htripleCovered :=
    @EndpointUnitDiskTriplePointInChosenDisk ι _ a b T r hT hrpos
  have hlocalForeignMiss :=
    @EndpointUnitDiskLocalPieceMeetsOnlyIncidentChord ι _ a b T r hmiss
  have hlocalSameCenter :=
    @EndpointUnitDiskLocalPiecesSameCenter T r hdisjoint
  sorry
