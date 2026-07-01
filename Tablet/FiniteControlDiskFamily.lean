import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: FiniteControlDiskFamily]
structure FiniteControlDiskFamily
    (C : PolygonalArc) (K : FinitePolygonalSet)
    (H Bad Avoid Control : Set (EuclideanSpace ℝ (Fin 2))) where
-- BODY
  index : Type
  fintype_index : Fintype index
  center : index → EuclideanSpace ℝ (Fin 2)
  radius : index → ℝ
  radius_pos : ∀ i : index, 0 < radius i
  control_eq :
    Control = ⋃ i : index,
      {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i}
  pairwise_closed_disks_disjoint :
    ∀ i j : index, i ≠ j →
      Disjoint
        {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) ≤ radius i}
        {z : EuclideanSpace ℝ (Fin 2) | dist z (center j) ≤ radius j}
  carrier_contacts_covered :
    C.carrier ∩ (H ∪ Bad ∪ Avoid) ⊆ Control
  vertices_covered :
    ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ C.vertices → p ∈ Control
  disk_arc_locality :
    ∀ i : index, ∃ J : Finset ℕ,
      J.card ≤ 2 ∧
        ∀ z : EuclideanSpace ℝ (Fin 2),
          z ∈
              {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} ∩
                C.carrier →
            ∃ j : ℕ,
              j ∈ J ∧
                ∃ hj : j + 1 < C.vertices.length,
                  z ∈ segment ℝ C.vertices[j] C.vertices[j + 1]
  crossing_disk_local_model :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ C.relativeInterior ∩ H →
        ∃ i : index,
          p ∈ {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} ∧
            ∃ j : ℕ,
              ∃ hj : j + 1 < C.vertices.length,
                p ∈ openSegment ℝ C.vertices[j] C.vertices[j + 1] ∧
                  ∃! s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
                    s ∈ K.segments ∧
                      p ∈ openSegment ℝ s.1 s.2 ∧
                        ¬ ∃ c : ℝ,
                          s.2 - s.1 =
                            c • (C.vertices[j + 1] - C.vertices[j])
  retained_segment :
    ∃ p q : EuclideanSpace ℝ (Fin 2),
      p ≠ q ∧ segment ℝ p q ⊆ C.relativeInterior \ Control
