import Tablet.PolygonalPathRetainedElementaryEdges

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathRetainedElementaryEdgeNoCutOpen]
lemma PolygonalPathRetainedElementaryEdgeNoCutOpen
    (γ : PolygonalPath)
    (cutVertices : Finset (EuclideanSpace ℝ (Fin 2)))
    (retainedEdgesData : PolygonalPathRetainedElementaryEdges γ cutVertices) :
    ∀ e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      e ∈ retainedEdgesData.retainedEdges →
        ∀ v : EuclideanSpace ℝ (Fin 2),
          v ∈ cutVertices → v ∉ openSegment ℝ e.1 e.2 := by
-- BODY
  intro e he v hv
  rcases retainedEdgesData.retained_edge_data e he with
    ⟨_hsrc, _htgt, _hne, i, hseg, k, hk, horient, _hsub, _hcarrier⟩
  rcases horient with hdir | hrev
  · subst e
    exact retainedEdgesData.elementary_no_cut_open i hseg k hk v hv
  · subst e
    simpa [openSegment_symm] using
      (retainedEdgesData.elementary_no_cut_open i hseg k hk v hv)

