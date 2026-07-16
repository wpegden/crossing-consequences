import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcOpenSegmentIndexUnique]
lemma PolygonalArcOpenSegmentIndexUnique (Q : PolygonalArc)
    (q : EuclideanSpace ℝ (Fin 2)) (s t : ℕ)
    (hs : s + 1 < Q.vertices.length)
    (ht : t + 1 < Q.vertices.length)
    (hqopen : q ∈ openSegment ℝ Q.vertices[s] Q.vertices[s + 1])
    (hqseg : q ∈ segment ℝ Q.vertices[t] Q.vertices[t + 1]) :
    s = t := by
-- BODY
  have hq_not_vertex : q ∉ Q.vertices := by
    intro hqmem
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp hqmem
    have hend_ne : Q.vertices[s] ≠ Q.vertices[s + 1] := by
      have hrel := Q.simple_vertices.rel_get_of_lt
        (a := ⟨s, by omega⟩) (b := ⟨s + 1, by omega⟩) (by simp)
      simpa [List.get_eq_getElem] using hrel
    by_cases hks : k = s
    · have hqeq : q = Q.vertices[s] := by simpa [hks] using hkeq.symm
      have hleft : Q.vertices[s] ∈ openSegment ℝ Q.vertices[s] Q.vertices[s + 1] := by
        simpa [hqeq] using hqopen
      exact hend_ne (left_mem_openSegment_iff.mp hleft)
    by_cases hks1 : k = s + 1
    · have hqeq : q = Q.vertices[s + 1] := by simpa [hks1] using hkeq.symm
      have hright : Q.vertices[s + 1] ∈ openSegment ℝ Q.vertices[s] Q.vertices[s + 1] := by
        simpa [hqeq] using hqopen
      exact hend_ne (right_mem_openSegment_iff.mp hright)
    exact Q.vertices_avoid_nonincident_interiors hs hk hks hks1
      (by simpa [hkeq] using hqopen)
  by_contra hst
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · have hinter := Q.segment_intersections hs ht hlt
    have hqinter :
        q ∈ segment ℝ Q.vertices[s] Q.vertices[s + 1] ∩
          segment ℝ Q.vertices[t] Q.vertices[t + 1] :=
      ⟨openSegment_subset_segment ℝ _ _ hqopen, hqseg⟩
    rw [hinter] at hqinter
    split at hqinter
    · have hqeq : q = Q.vertices[t] := by simpa using hqinter
      exact hq_not_vertex (by rw [hqeq]; exact List.getElem_mem _)
    · exact hqinter
  · have hinter := Q.segment_intersections ht hs hgt
    have hqinter :
        q ∈ segment ℝ Q.vertices[t] Q.vertices[t + 1] ∩
          segment ℝ Q.vertices[s] Q.vertices[s + 1] :=
      ⟨hqseg, openSegment_subset_segment ℝ _ _ hqopen⟩
    rw [hinter] at hqinter
    split at hqinter
    · have hqeq : q = Q.vertices[s] := by simpa using hqinter
      exact hq_not_vertex (by rw [hqeq]; exact List.getElem_mem _)
    · exact hqinter
