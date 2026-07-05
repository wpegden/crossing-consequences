import Mathlib.Data.Set.Card.Arithmetic
import Tablet.Preamble
import Tablet.TriangleAffineBasisBarycentricCoordinates
import Tablet.TriangleNoncollinearAffineBasis
import Tablet.TriangleSegmentBarycentricSideParameterCounts
import Tablet.TriangleSegmentNoOverlapIntersectionSubsingleton
import Tablet.TriangleSegmentParametrizationInjective

open Classical
noncomputable section

-- [TABLET NODE: TriangleSegmentBoundaryParityToggle]
lemma TriangleSegmentBoundaryParityToggle
    (x y z a b : EuclideanSpace ℝ (Fin 2))
    (hxy : x ≠ y)
    (hza : z ≠ a) (hab : a ≠ b) (hbz : b ≠ z)
    (hncol : ¬ ∃ c : ℝ, b - a = c • (z - a))
    (hxOff : x ∉ segment ℝ z a ∧ x ∉ segment ℝ a b ∧ x ∉ segment ℝ b z)
    (hyOff : y ∉ segment ℝ z a ∧ y ∉ segment ℝ a b ∧ y ∉ segment ℝ b z)
    (hzMiss : z ∉ segment ℝ x y)
    (haMiss : a ∉ segment ℝ x y)
    (hbMiss : b ∉ segment ℝ x y)
    (hNoOverlapZA :
      ¬ ∃ u v : EuclideanSpace ℝ (Fin 2),
        u ≠ v ∧ segment ℝ u v ⊆ segment ℝ x y ∩ segment ℝ z a)
    (hNoOverlapAB :
      ¬ ∃ u v : EuclideanSpace ℝ (Fin 2),
        u ≠ v ∧ segment ℝ u v ⊆ segment ℝ x y ∩ segment ℝ a b)
    (hNoOverlapBZ :
      ¬ ∃ u v : EuclideanSpace ℝ (Fin 2),
        u ≠ v ∧ segment ℝ u v ⊆ segment ℝ x y ∩ segment ℝ b z)
    (hTransZA :
      ∀ w : EuclideanSpace ℝ (Fin 2),
        w ∈ openSegment ℝ x y →
          w ∈ openSegment ℝ z a →
            ¬ ∃ c : ℝ, a - z = c • (y - x))
    (hTransAB :
      ∀ w : EuclideanSpace ℝ (Fin 2),
        w ∈ openSegment ℝ x y →
          w ∈ openSegment ℝ a b →
            ¬ ∃ c : ℝ, b - a = c • (y - x))
    (hTransBZ :
      ∀ w : EuclideanSpace ℝ (Fin 2),
        w ∈ openSegment ℝ x y →
          w ∈ openSegment ℝ b z →
            ¬ ∃ c : ℝ, z - b = c • (y - x)) :
    Odd
      (Set.ncard (openSegment ℝ x y ∩ openSegment ℝ z a) +
        Set.ncard (openSegment ℝ x y ∩ openSegment ℝ a b) +
          Set.ncard (openSegment ℝ x y ∩ openSegment ℝ b z)) ↔
      decide
          (x ∈
            convexHull ℝ ({z, a, b} : Set (EuclideanSpace ℝ (Fin 2))) \
              (segment ℝ z a ∪ segment ℝ a b ∪ segment ℝ b z)) ≠
        decide
          (y ∈
            convexHull ℝ ({z, a, b} : Set (EuclideanSpace ℝ (Fin 2))) \
              (segment ℝ z a ∪ segment ℝ a b ∪ segment ℝ b z)) := by
-- BODY
  have hparam := TriangleSegmentParametrizationInjective x y hxy
  have hZA := TriangleSegmentNoOverlapIntersectionSubsingleton x y z a hNoOverlapZA
  have hAB := TriangleSegmentNoOverlapIntersectionSubsingleton x y a b hNoOverlapAB
  have hBZ := TriangleSegmentNoOverlapIntersectionSubsingleton x y b z hNoOverlapBZ
  have hfiniteZA :
      Set.Finite (openSegment ℝ x y ∩ openSegment ℝ z a :
        Set (EuclideanSpace ℝ (Fin 2))) := hZA.2
  have hfiniteAB :
      Set.Finite (openSegment ℝ x y ∩ openSegment ℝ a b :
        Set (EuclideanSpace ℝ (Fin 2))) := hAB.2
  have hfiniteBZ :
      Set.Finite (openSegment ℝ x y ∩ openSegment ℝ b z :
        Set (EuclideanSpace ℝ (Fin 2))) := hBZ.2
  rcases TriangleNoncollinearAffineBasis z a b hza hncol with ⟨β, hβz, hβa, hβb⟩
  have hbary := TriangleAffineBasisBarycentricCoordinates β
  have htriangleInterior :
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈
            convexHull ℝ ({z, a, b} : Set (EuclideanSpace ℝ (Fin 2))) \
              (segment ℝ z a ∪ segment ℝ a b ∪ segment ℝ b z) ↔
          0 < β.coord 0 p ∧ 0 < β.coord 1 p ∧ 0 < β.coord 2 p := by
    intro p
    simpa [hβz, hβa, hβb] using hbary.1 p
  have hsideZA :
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ openSegment ℝ z a ↔
          0 < β.coord 0 p ∧ 0 < β.coord 1 p ∧ β.coord 2 p = 0 := by
    intro p
    simpa [hβz, hβa, hβb] using hbary.2.1 p
  have hsideAB :
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ openSegment ℝ a b ↔
          β.coord 0 p = 0 ∧ 0 < β.coord 1 p ∧ 0 < β.coord 2 p := by
    intro p
    simpa [hβz, hβa, hβb] using hbary.2.2.1 p
  have hsideBZ :
      ∀ p : EuclideanSpace ℝ (Fin 2),
        p ∈ openSegment ℝ b z ↔
          0 < β.coord 0 p ∧ β.coord 1 p = 0 ∧ 0 < β.coord 2 p := by
    intro p
    simpa [hβz, hβa, hβb] using hbary.2.2.2 p
  have hparamCounts := TriangleSegmentBarycentricSideParameterCounts β x y hxy
  have hZA_params :
      Set.ncard (openSegment ℝ x y ∩ openSegment ℝ z a) =
        Set.ncard
          {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
            0 < β.coord 0 (AffineMap.lineMap x y t) ∧
            0 < β.coord 1 (AffineMap.lineMap x y t) ∧
            β.coord 2 (AffineMap.lineMap x y t) = 0} := by
    simpa [hβz, hβa, hβb] using hparamCounts.1
  have hAB_params :
      Set.ncard (openSegment ℝ x y ∩ openSegment ℝ a b) =
        Set.ncard
          {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
            β.coord 0 (AffineMap.lineMap x y t) = 0 ∧
            0 < β.coord 1 (AffineMap.lineMap x y t) ∧
            0 < β.coord 2 (AffineMap.lineMap x y t)} := by
    simpa [hβz, hβa, hβb] using hparamCounts.2.1
  have hBZ_params :
      Set.ncard (openSegment ℝ x y ∩ openSegment ℝ b z) =
        Set.ncard
          {t : ℝ | t ∈ Set.Ioo (0 : ℝ) 1 ∧
            0 < β.coord 0 (AffineMap.lineMap x y t) ∧
            β.coord 1 (AffineMap.lineMap x y t) = 0 ∧
            0 < β.coord 2 (AffineMap.lineMap x y t)} := by
    simpa [hβz, hβa, hβb] using hparamCounts.2.2
  sorry
