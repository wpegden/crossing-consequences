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
  carrier_eq : K.carrier = H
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
        (∀ j : ℕ, j ∈ J → j + 1 < C.vertices.length) ∧
          (∀ j k : ℕ, j ∈ J → k ∈ J → j ≠ k →
            j + 1 = k ∨ k + 1 = j) ∧
        ∀ z : EuclideanSpace ℝ (Fin 2),
          z ∈
              {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} ∩
                C.carrier →
            ∃ j : ℕ,
              j ∈ J ∧
                ∃ hj : j + 1 < C.vertices.length,
                  z ∈ segment ℝ C.vertices[j] C.vertices[j + 1]
  disk_arc_nonspanning :
    ∀ i : index, ∀ j : ℕ, ∀ hj : j + 1 < C.vertices.length,
      ¬ segment ℝ C.vertices[j] C.vertices[j + 1] ⊆
        {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i}
  disk_boundary_crosses_listed_segments :
    ∀ i : index, ∀ j : ℕ, ∀ hj : j + 1 < C.vertices.length,
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
        let p : EuclideanSpace ℝ (Fin 2) :=
          (1 - θ) • C.vertices[j] + θ • C.vertices[j + 1]
        dist p (center i) = radius i →
          (∃ δ : ℝ, 0 < δ ∧ θ + δ ≤ 1 ∧
            ∀ t : ℝ, 0 < t → t ≤ δ →
              let τ : ℝ := θ + t
              let z : EuclideanSpace ℝ (Fin 2) :=
                (1 - τ) • C.vertices[j] + τ • C.vertices[j + 1]
              dist z (center i) < radius i) ∨
            (∃ δ : ℝ, 0 < δ ∧ δ ≤ θ ∧
              ∀ t : ℝ, 0 < t → t ≤ δ →
                let τ : ℝ := θ - t
                let z : EuclideanSpace ℝ (Fin 2) :=
                  (1 - τ) • C.vertices[j] + τ • C.vertices[j + 1]
                dist z (center i) < radius i)
  disk_classification :
    ∀ i : index,
      (C.source ∈
          {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} ∨
        C.target ∈
          {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i}) ∨
        (∃ v : EuclideanSpace ℝ (Fin 2),
          v ∈ C.vertices ∧
            v ≠ C.source ∧
              v ≠ C.target ∧
                v ∈
                  {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i}) ∨
          (∃ p : EuclideanSpace ℝ (Fin 2),
            p ∈
                {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} ∧
              p ∈ C.relativeInterior ∩ H) ∨
            (∃ p : EuclideanSpace ℝ (Fin 2),
              p ∈
                  {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} ∧
                p ∈ C.carrier ∩ (Bad ∪ Avoid) ∧
                  p ∉ H ∧
                    ∀ q : EuclideanSpace ℝ (Fin 2),
                      q ∈
                          {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} →
                        q ∈ C.carrier ∩ (Bad ∪ Avoid) →
                          q ∉ H →
                            q = p)
  crossing_disk_local_model :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ C.relativeInterior ∩ H →
        ∃ i : index,
          p ∈ {z : EuclideanSpace ℝ (Fin 2) | dist z (center i) < radius i} ∧
            ∃ j : ℕ,
              ∃ hj : j + 1 < C.vertices.length,
                p ∈ openSegment ℝ C.vertices[j] C.vertices[j + 1] ∧
                  ∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
                    s ∈ K.segments ∧
                      p ∈ openSegment ℝ s.1 s.2 ∧
                        (∀ t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
                          t ∈ K.segments →
                            p ∈ openSegment ℝ t.1 t.2 →
                              t = s) ∧
                          ¬ ∃ c : ℝ,
                            s.2 - s.1 =
                              c • (C.vertices[j + 1] - C.vertices[j])
  retained_segment :
    ∃ p q : EuclideanSpace ℝ (Fin 2),
      p ≠ q ∧ segment ℝ p q ⊆ C.relativeInterior \ Control
