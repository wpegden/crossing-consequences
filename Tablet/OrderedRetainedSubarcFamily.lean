import Tablet.FiniteControlDiskFamily

open Classical
noncomputable section

-- [TABLET NODE: OrderedRetainedSubarcFamily]
structure OrderedRetainedSubarcFamily
    (C : PolygonalArc) (K : FinitePolygonalSet)
    (H Bad Avoid Control : Set (EuclideanSpace ℝ (Fin 2)))
    (Dsk : FiniteControlDiskFamily C K H Bad Avoid Control) where
-- BODY
  n : ℕ
  Core : ℕ → PolygonalArc
  leftEndpoint : ℕ → EuclideanSpace ℝ (Fin 2)
  rightEndpoint : ℕ → EuclideanSpace ℝ (Fin 2)
  segmentIndex : ℕ → ℕ
  entryParam : ℕ → ℝ
  exitParam : ℕ → ℝ
  gapCarrier : ℕ → Set (EuclideanSpace ℝ (Fin 2))
  gapDisk : ∀ i : ℕ, i < n → Dsk.index
  incidentDisk : ℕ → Dsk.index → Prop
  core_subset_retained :
    ∀ i : ℕ, i ≤ n → (Core i).carrier ⊆ C.relativeInterior \ Control
  core_avoid_forbidden :
    ∀ i : ℕ, i ≤ n →
      (Core i).carrier ∩ (H ∪ Bad ∪ Avoid) =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  core_compact :
    ∀ i : ℕ, i ≤ n → IsCompact (Core i).carrier
  endpoints_distinct :
    ∀ i : ℕ, i ≤ n → leftEndpoint i ≠ rightEndpoint i
  core_source_eq :
    ∀ i : ℕ, i ≤ n → (Core i).source = leftEndpoint i
  core_target_eq :
    ∀ i : ℕ, i ≤ n → (Core i).target = rightEndpoint i
  core_segment :
    ∀ i : ℕ, i ≤ n →
      (Core i).carrier = segment ℝ (leftEndpoint i) (rightEndpoint i)
  leftEndpoint_mem_core :
    ∀ i : ℕ, i ≤ n → leftEndpoint i ∈ (Core i).carrier
  rightEndpoint_mem_core :
    ∀ i : ℕ, i ≤ n → rightEndpoint i ∈ (Core i).carrier
  endpoint_on_listed_segment :
    ∀ i : ℕ, i ≤ n →
      ∃ hseg : segmentIndex i + 1 < C.vertices.length,
        leftEndpoint i ∈
            segment ℝ C.vertices[segmentIndex i] C.vertices[segmentIndex i + 1] ∧
          rightEndpoint i ∈
            segment ℝ C.vertices[segmentIndex i] C.vertices[segmentIndex i + 1]
  endpoint_param_positions :
    ∀ i : ℕ, i ≤ n →
      ∃ hseg : segmentIndex i + 1 < C.vertices.length,
        leftEndpoint i =
            (1 - entryParam i) • C.vertices[segmentIndex i] +
              entryParam i • C.vertices[segmentIndex i + 1] ∧
          rightEndpoint i =
            (1 - exitParam i) • C.vertices[segmentIndex i] +
              exitParam i • C.vertices[segmentIndex i + 1]
  parameter_bounds :
    ∀ i : ℕ, i ≤ n → 0 ≤ entryParam i ∧ entryParam i < exitParam i ∧
      exitParam i ≤ 1
  traversal_order :
    ∀ i j : ℕ, i ≤ n → j ≤ n → i < j →
      segmentIndex i < segmentIndex j ∨
        (segmentIndex i = segmentIndex j ∧ exitParam i ≤ entryParam j)
  nonconsecutive_disjoint :
    ∀ i j : ℕ, i ≤ n → j ≤ n → i + 1 < j →
      Disjoint (Core i).carrier (Core j).carrier
  covers_retained :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ C.relativeInterior \ Control →
        ∃ i : ℕ, i ≤ n ∧ p ∈ (Core i).carrier
  gap_right_boundary :
    ∀ i : ℕ, (hi : i < n) →
      dist (rightEndpoint i) (Dsk.center (gapDisk i hi)) =
        Dsk.radius (gapDisk i hi)
  gap_left_boundary :
    ∀ i : ℕ, (hi : i < n) →
      dist (leftEndpoint (i + 1)) (Dsk.center (gapDisk i hi)) =
        Dsk.radius (gapDisk i hi)
  gap_right_core_closed_disk_only_endpoint :
    ∀ i : ℕ, (hi : i < n) →
      (Core i).carrier ∩
          {z : EuclideanSpace ℝ (Fin 2) |
            dist z (Dsk.center (gapDisk i hi)) ≤
              Dsk.radius (gapDisk i hi)} ⊆
        ({rightEndpoint i} : Set (EuclideanSpace ℝ (Fin 2)))
  gap_left_core_closed_disk_only_endpoint :
    ∀ i : ℕ, (hi : i < n) →
      (Core (i + 1)).carrier ∩
          {z : EuclideanSpace ℝ (Fin 2) |
            dist z (Dsk.center (gapDisk i hi)) ≤
              Dsk.radius (gapDisk i hi)} ⊆
        ({leftEndpoint (i + 1)} : Set (EuclideanSpace ℝ (Fin 2)))
  right_gap_parameter_neighborhood :
    ∀ i : ℕ, (hi : i < n) →
      ∃ hseg : segmentIndex i + 1 < C.vertices.length,
        ∃ δ : ℝ, 0 < δ ∧ exitParam i + δ ≤ 1 ∧
          ∀ t : ℝ, 0 < t → t ≤ δ →
            let τ : ℝ := exitParam i + t
            let z : EuclideanSpace ℝ (Fin 2) :=
              (1 - τ) • C.vertices[segmentIndex i] +
                τ • C.vertices[segmentIndex i + 1]
            z ∈ gapCarrier i ∧
              dist z (Dsk.center (gapDisk i hi)) <
                Dsk.radius (gapDisk i hi)
  left_gap_parameter_neighborhood :
    ∀ i : ℕ, (hi : i < n) →
      ∃ hseg : segmentIndex (i + 1) + 1 < C.vertices.length,
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ entryParam (i + 1) ∧
          ∀ t : ℝ, 0 < t → t ≤ δ →
            let τ : ℝ := entryParam (i + 1) - t
            let z : EuclideanSpace ℝ (Fin 2) :=
              (1 - τ) • C.vertices[segmentIndex (i + 1)] +
                τ • C.vertices[segmentIndex (i + 1) + 1]
            z ∈ gapCarrier i ∧
              dist z (Dsk.center (gapDisk i hi)) <
                Dsk.radius (gapDisk i hi)
  gap_right_incident :
    ∀ i : ℕ, (hi : i < n) → incidentDisk i (gapDisk i hi)
  gap_left_incident :
    ∀ i : ℕ, (hi : i < n) → incidentDisk (i + 1) (gapDisk i hi)
  core_disjoint_nonincident_closed_disk :
    ∀ i : ℕ, i ≤ n → ∀ d : Dsk.index, ¬ incidentDisk i d →
      Disjoint (Core i).carrier
        {z : EuclideanSpace ℝ (Fin 2) |
          dist z (Dsk.center d) ≤ Dsk.radius d}
  incident_closed_disk_meets_core_only_at_endpoints :
    ∀ i : ℕ, i ≤ n → ∀ d : Dsk.index, incidentDisk i d →
      (Core i).carrier ∩
          {z : EuclideanSpace ℝ (Fin 2) |
            dist z (Dsk.center d) ≤ Dsk.radius d} ⊆
        ({leftEndpoint i, rightEndpoint i} :
          Set (EuclideanSpace ℝ (Fin 2)))
  gap_right_mem :
    ∀ i : ℕ, i < n → rightEndpoint i ∈ gapCarrier i
  gap_left_mem :
    ∀ i : ℕ, i < n → leftEndpoint (i + 1) ∈ gapCarrier i
  gap_subset_carrier :
    ∀ i : ℕ, i < n → gapCarrier i ⊆ C.carrier
  gap_subset_closed_disk :
    ∀ i : ℕ, (hi : i < n) →
      gapCarrier i ⊆
        {z : EuclideanSpace ℝ (Fin 2) |
          dist z (Dsk.center (gapDisk i hi)) ≤
            Dsk.radius (gapDisk i hi)}
  gap_interior_subset_control_disk :
    ∀ i : ℕ, (hi : i < n) →
      gapCarrier i \
          ({rightEndpoint i, leftEndpoint (i + 1)} :
            Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {z : EuclideanSpace ℝ (Fin 2) |
          dist z (Dsk.center (gapDisk i hi)) <
            Dsk.radius (gapDisk i hi)}
  gap_retained_part :
    ∀ i : ℕ, i < n →
      gapCarrier i ∩ (C.relativeInterior \ Control) =
        ({rightEndpoint i, leftEndpoint (i + 1)} :
          Set (EuclideanSpace ℝ (Fin 2)))
