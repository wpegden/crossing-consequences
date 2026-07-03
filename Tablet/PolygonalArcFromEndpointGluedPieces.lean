import Tablet.PolygonalArcEndpointGluedVerticesBasic
import Tablet.PolygonalArcFromConcatenatedPieces

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcFromEndpointGluedPieces]
lemma PolygonalArcFromEndpointGluedPieces
    (pieces : List PolygonalArc)
    (source target : EuclideanSpace ℝ (Fin 2))
    (hpieces : pieces ≠ [])
    (first_source :
      ∀ Γ, pieces.head? = some Γ → Γ.source = source)
    (last_target :
      ∀ Γ, pieces.getLast? = some Γ → Γ.target = target)
    (simple_vertices :
      (PolygonalArcEndpointGluedVertices pieces).Nodup)
    (segment_intersections :
      ∀ ⦃i j : ℕ⦄,
        (hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length) →
        (hj : j + 1 < (PolygonalArcEndpointGluedVertices pieces).length) →
        i < j →
        (segment ℝ (PolygonalArcEndpointGluedVertices pieces)[i]
              (PolygonalArcEndpointGluedVertices pieces)[i + 1] ∩
            segment ℝ (PolygonalArcEndpointGluedVertices pieces)[j]
              (PolygonalArcEndpointGluedVertices pieces)[j + 1]) =
          if j = i + 1 then
            {(PolygonalArcEndpointGluedVertices pieces)[j]}
          else ∅)
    (vertices_avoid_nonincident_interiors :
      ∀ ⦃i k : ℕ⦄,
        (hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length) →
        (hk : k < (PolygonalArcEndpointGluedVertices pieces).length) →
        k ≠ i →
        k ≠ i + 1 →
        (PolygonalArcEndpointGluedVertices pieces)[k] ∉
          openSegment ℝ (PolygonalArcEndpointGluedVertices pieces)[i]
            (PolygonalArcEndpointGluedVertices pieces)[i + 1])
    (carrier_eq_pieces :
      {p | ∃ i : ℕ,
        ∃ hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length,
          p ∈ segment ℝ (PolygonalArcEndpointGluedVertices pieces)[i]
            (PolygonalArcEndpointGluedVertices pieces)[i + 1]} =
        {p | ∃ Γ : PolygonalArc, Γ ∈ pieces ∧ p ∈ Γ.carrier})
    (piece_relativeInterior_subset :
      ∀ Γ, Γ ∈ pieces →
        Γ.relativeInterior ⊆
          {p | ∃ i : ℕ,
            ∃ hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length,
              p ∈ segment ℝ (PolygonalArcEndpointGluedVertices pieces)[i]
                (PolygonalArcEndpointGluedVertices pieces)[i + 1]} \
            ({source, target} : Set (EuclideanSpace ℝ (Fin 2))))
    (piece_segment_lift :
      ∀ Γ, Γ ∈ pieces →
        ∀ m (hm : m + 1 < Γ.vertices.length),
          ∃ i : ℕ,
            ∃ hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length,
              (((PolygonalArcEndpointGluedVertices pieces)[i] =
                    Γ.vertices[m] ∧
                  (PolygonalArcEndpointGluedVertices pieces)[i + 1] =
                    Γ.vertices[m + 1]) ∨
                ((PolygonalArcEndpointGluedVertices pieces)[i] =
                    Γ.vertices[m + 1] ∧
                  (PolygonalArcEndpointGluedVertices pieces)[i + 1] =
                    Γ.vertices[m])))
    (segment_localized :
      ∀ i
        (hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length),
        ∃ Γ : PolygonalArc, Γ ∈ pieces ∧
          ∃ m : ℕ, ∃ hm : m + 1 < Γ.vertices.length,
            (((PolygonalArcEndpointGluedVertices pieces)[i] =
                  Γ.vertices[m] ∧
                (PolygonalArcEndpointGluedVertices pieces)[i + 1] =
                  Γ.vertices[m + 1]) ∨
              ((PolygonalArcEndpointGluedVertices pieces)[i] =
                  Γ.vertices[m + 1] ∧
                (PolygonalArcEndpointGluedVertices pieces)[i + 1] =
                  Γ.vertices[m]))) :
    ∃ Γ : PolygonalArc,
      Γ.vertices = PolygonalArcEndpointGluedVertices pieces ∧
        Γ.source = source ∧
          Γ.target = target ∧
            Γ.carrier =
              {p | ∃ piece : PolygonalArc, piece ∈ pieces ∧ p ∈ piece.carrier} ∧
              Γ.relativeInterior =
                {p | ∃ piece : PolygonalArc, piece ∈ pieces ∧ p ∈ piece.carrier} \
                  ({source, target} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                (∀ piece, piece ∈ pieces → piece.relativeInterior ⊆ Γ.relativeInterior) ∧
                  (∀ piece, piece ∈ pieces →
                    ∀ m (hm : m + 1 < piece.vertices.length),
                      ∃ i : ℕ, ∃ hi : i + 1 < Γ.vertices.length,
                        ((Γ.vertices[i] = piece.vertices[m] ∧
                            Γ.vertices[i + 1] = piece.vertices[m + 1]) ∨
                          (Γ.vertices[i] = piece.vertices[m + 1] ∧
                            Γ.vertices[i + 1] = piece.vertices[m]))) ∧
                    (∀ i (hi : i + 1 < Γ.vertices.length),
                      ∃ piece : PolygonalArc, piece ∈ pieces ∧
                        ∃ m : ℕ, ∃ hm : m + 1 < piece.vertices.length,
                          ((Γ.vertices[i] = piece.vertices[m] ∧
                              Γ.vertices[i + 1] = piece.vertices[m + 1]) ∨
                            (Γ.vertices[i] = piece.vertices[m + 1] ∧
                              Γ.vertices[i + 1] = piece.vertices[m]))) := by
-- BODY
  have hbasic := PolygonalArcEndpointGluedVerticesBasic pieces hpieces
  have hsource :
      (PolygonalArcEndpointGluedVertices pieces).head? = some source := by
    cases pieces with
    | nil => contradiction
    | cons Γ rest =>
        have hhead :
            (PolygonalArcEndpointGluedVertices (Γ :: rest)).head? =
              some Γ.source :=
          (PolygonalArcEndpointGluedVerticesBasic (Γ :: rest) (by simp)).2.1 Γ rfl
        have hΓ : Γ.source = source := first_source Γ rfl
        simpa [hΓ] using hhead
  have hlast_exists :
      ∃ Γ : PolygonalArc, pieces.getLast? = some Γ := by
    rcases List.eq_nil_or_concat pieces with hnil | ⟨init, Γ, hconcat⟩
    · exact False.elim (hpieces hnil)
    · refine ⟨Γ, ?_⟩
      simp [hconcat]
  have htarget :
      (PolygonalArcEndpointGluedVertices pieces).getLast? = some target := by
    rcases hlast_exists with ⟨Γ, hΓ⟩
    have hlast_glued := hbasic.2.2 Γ hΓ
    have hΓtarget : Γ.target = target := last_target Γ hΓ
    simpa [hΓtarget] using hlast_glued
  let edgeSet : Set (EuclideanSpace ℝ (Fin 2)) :=
    {p | ∃ i : ℕ,
      ∃ hi : i + 1 < (PolygonalArcEndpointGluedVertices pieces).length,
        p ∈ segment ℝ (PolygonalArcEndpointGluedVertices pieces)[i]
          (PolygonalArcEndpointGluedVertices pieces)[i + 1]}
  rcases PolygonalArcFromConcatenatedPieces
      (pieces := pieces)
      (vertices := PolygonalArcEndpointGluedVertices pieces)
      (source := source)
      (target := target)
      (edgeSet := edgeSet)
      (edgeSet_eq := by rfl)
      (length_ge_two := hbasic.1)
      (source_eq_head := hsource)
      (target_eq_last := htarget)
      (simple_vertices := simple_vertices)
      (segment_intersections := by
        intro i j hi hj hij
        exact segment_intersections hi hj hij)
      (vertices_avoid_nonincident_interiors := by
        intro i k hi hk hki hkine
        exact vertices_avoid_nonincident_interiors hi hk hki hkine)
      (carrier_eq_pieces := by
        simpa [edgeSet] using carrier_eq_pieces)
      (piece_relativeInterior_subset := by
        intro Γ hΓ p hp
        simpa [edgeSet] using piece_relativeInterior_subset Γ hΓ hp)
      (piece_segment_lift := by
        intro Γ hΓ m hm
        simpa using piece_segment_lift Γ hΓ m hm)
      (segment_localized := by
        intro i hi
        simpa using segment_localized i hi) with
    ⟨Γ, hvertices, hΓsource, hΓtarget, hcarrier, hrelativeInterior,
      hpiece_subset, hpiece_lift, hsegment_localized⟩
  exact ⟨Γ, hvertices, hΓsource, hΓtarget, hcarrier, hrelativeInterior,
    hpiece_subset, hpiece_lift, hsegment_localized⟩
