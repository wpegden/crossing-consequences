import Mathlib.Data.Set.Card.Arithmetic
import Tablet.Preamble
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
  sorry
