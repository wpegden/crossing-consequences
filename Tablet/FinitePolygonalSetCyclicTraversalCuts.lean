import Tablet.SimpleClosedPolygonalCurve
import Tablet.FinitePolygonalSet

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicTraversalCuts]
structure FinitePolygonalSetCyclicTraversalCuts
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet) where
-- BODY
  successor : Equiv.Perm {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points}
  arcCarrier :
    {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points} →
      Set (EuclideanSpace ℝ (Fin 2))
  arcInterior :
    {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points} →
      Set (EuclideanSpace ℝ (Fin 2))
  successor_single_cycle :
    ∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
      ∃ n : ℕ, (successor^[n]) p = q
  successor_nondegenerate :
    ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
      p.1 ≠ (successor p).1
  arc_start_mem :
    ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
      p.1 ∈ arcCarrier p
  arc_target_mem :
    ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
      (successor p).1 ∈ arcCarrier p
  arc_in_curve :
    ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
      arcCarrier p ⊆ J.carrier
  curve_covered_by_arcs :
    J.carrier ⊆
      ⋃ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points}, arcCarrier p
  arcInterior_eq :
    ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
      arcInterior p =
        arcCarrier p \ ({p.1, (successor p).1} : Set (EuclideanSpace ℝ (Fin 2)))
  no_listed_point_in_arcInterior :
    ∀ (p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points})
      (v : EuclideanSpace ℝ (Fin 2)),
        v ∈ K.points → v ∉ arcInterior p
  arcInteriors_disjoint :
    ∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
      p ≠ q → Disjoint (arcInterior p) (arcInterior q)
