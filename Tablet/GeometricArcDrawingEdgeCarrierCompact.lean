import Tablet.GeometricArcDrawing

open Classical
noncomputable section

-- [TABLET NODE: GeometricArcDrawingEdgeCarrierCompact]
lemma GeometricArcDrawingEdgeCarrierCompact {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (e : G.edgeFinset) : IsCompact (D.edgeCarrier e) := by
-- BODY
  rcases D.edge_is_simple_lineSegment_or_circularArc e with hline | harc
  · rcases hline with ⟨_hne, hcarrier, _hrel⟩
    rw [hcarrier, segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  · rcases harc with ⟨_c, _r, γ, _hr, hγcont, _hγinj, _hcircle, _hsource, _htarget,
      hcarrier, _hrel⟩
    rw [hcarrier]
    exact isCompact_range hγcont
