import Tablet.FinitePolygonalSetCyclicSuccessorOrder
import Tablet.FinitePolygonalSetCyclicOrderedPieceCoveredByListedSegments
import Tablet.FinitePolygonalSetCyclicAdjacentPiecesSameListedSegment

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicSuccessorPiecesContained]
lemma FinitePolygonalSetCyclicSuccessorPiecesContained
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier)
    (D : FinitePolygonalSetCyclicTraversalCuts J K) :
    (J.carrier =
      ⋃ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        segment ℝ p.1 (D.successor p).1) ∧
      (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        ∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          s ∈ K.segments ∧
            segment ℝ p.1 (D.successor p).1 ⊆ segment ℝ s.1 s.2) ∧
      (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        D.arcCarrier p = segment ℝ p.1 (D.successor p).1) ∧
      (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        openSegment ℝ p.1 (D.successor p).1 ⊆ D.arcInterior p) ∧
      (∀ (p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points})
          (v : EuclideanSpace ℝ (Fin 2)),
        v ∈ K.points → v ∉ openSegment ℝ p.1 (D.successor p).1) ∧
      (∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        p ≠ q →
          Disjoint (openSegment ℝ p.1 (D.successor p).1)
            (openSegment ℝ q.1 (D.successor q).1)) := by
-- BODY
  have hArcCarrier :
      ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        D.arcCarrier p = segment ℝ p.1 (D.successor p).1 := by
    intro p
    sorry
  have hContained :
      ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        ∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          s ∈ K.segments ∧
            segment ℝ p.1 (D.successor p).1 ⊆ segment ℝ s.1 s.2 := by
    intro p
    have hPieceCoveredBySegments :
        ∀ i : D.pieceIndex,
          i ∈ D.arcPieceOrder p →
            D.pieceCarrier i ⊆
              ⋃ s : {s // s ∈ K.segments}, segment ℝ s.1.1 s.1.2 := by
      intro i hi
      exact
        FinitePolygonalSetCyclicOrderedPieceCoveredByListedSegments
          J K hKJ D p i hi
    have hPiecePoint_on_segment :
        ∀ (i : D.pieceIndex), i ∈ D.arcPieceOrder p →
          ∀ x : EuclideanSpace ℝ (Fin 2),
            x ∈ D.pieceCarrier i →
              ∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
                s ∈ K.segments ∧ x ∈ segment ℝ s.1 s.2 := by
      intro i hi x hx
      have hxU := hPieceCoveredBySegments i hi hx
      rcases Set.mem_iUnion.mp hxU with ⟨s, hxs⟩
      exact ⟨s.1, s.2, hxs⟩
    have hNonlisted_segment_unique :
        ∀ x : EuclideanSpace ℝ (Fin 2), x ∉ K.points →
          ∀ s t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            s ∈ K.segments → t ∈ K.segments →
              x ∈ segment ℝ s.1 s.2 → x ∈ segment ℝ t.1 t.2 → s = t := by
      intro x hxnot s t hs ht hxs hxt
      by_contra hst
      exact hxnot (K.segment_intersections_listed s t hs ht hst x hxs hxt)
    have hAdjacentPiecesSameSegment :
        ∀ n (hn : n + 1 < (D.arcPieceOrder p).length)
          (s t : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)),
          s ∈ K.segments → t ∈ K.segments →
            D.pieceCarrier ((D.arcPieceOrder p)[n]) ⊆ segment ℝ s.1 s.2 →
            D.pieceCarrier ((D.arcPieceOrder p)[n + 1]) ⊆
              segment ℝ t.1 t.2 →
            s = t := by
      intro n hn s t hs ht hleft hright
      exact
        FinitePolygonalSetCyclicAdjacentPiecesSameListedSegment
          J K D p n hn s t hs ht hleft hright
    sorry
  have hcarrier :
      J.carrier =
        ⋃ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
          segment ℝ p.1 (D.successor p).1 := by
    apply le_antisymm
    · intro x hx
      rcases Set.mem_iUnion.mp (D.curve_covered_by_arcs hx) with ⟨p, hxp⟩
      exact Set.mem_iUnion.2 ⟨p, by simpa [hArcCarrier p] using hxp⟩
    · intro x hx
      rcases Set.mem_iUnion.mp hx with ⟨p, hxp⟩
      exact D.arc_in_curve p (by simpa [hArcCarrier p] using hxp)
  have hopen_subset :
      ∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        openSegment ℝ p.1 (D.successor p).1 ⊆ D.arcInterior p := by
    intro p x hx
    rw [D.arcInterior_eq p, hArcCarrier p]
    refine ⟨openSegment_subset_segment ℝ p.1 (D.successor p).1 hx, ?_⟩
    have hx_left : x ≠ p.1 := by
      intro h
      have hmem : p.1 ∈ openSegment ℝ p.1 (D.successor p).1 := by
        simpa [h] using hx
      exact D.successor_nondegenerate p
        ((left_mem_openSegment_iff (𝕜 := ℝ) (x := p.1) (y := (D.successor p).1)).1 hmem)
    have hx_right : x ≠ (D.successor p).1 := by
      intro h
      have hmem : (D.successor p).1 ∈ openSegment ℝ p.1 (D.successor p).1 := by
        simpa [h] using hx
      exact D.successor_nondegenerate p
        ((right_mem_openSegment_iff (𝕜 := ℝ) (x := p.1) (y := (D.successor p).1)).1 hmem)
    simp [hx_left, hx_right]
  have hno_listed_open :
      ∀ (p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points})
          (v : EuclideanSpace ℝ (Fin 2)),
        v ∈ K.points → v ∉ openSegment ℝ p.1 (D.successor p).1 := by
    intro p v hv hvin
    exact D.no_listed_point_in_arcInterior p v hv (hopen_subset p hvin)
  have hopen_disjoint :
      ∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        p ≠ q →
          Disjoint (openSegment ℝ p.1 (D.successor p).1)
            (openSegment ℝ q.1 (D.successor q).1) := by
    intro p q hpq
    exact (D.arcInteriors_disjoint p q hpq).mono (hopen_subset p) (hopen_subset q)
  exact
    ⟨hcarrier, hContained, hArcCarrier, hopen_subset, hno_listed_open,
      hopen_disjoint⟩
