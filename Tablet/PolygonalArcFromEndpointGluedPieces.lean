import Tablet.PolygonalArcEndpointGluedVerticesBasic
import Tablet.PolygonalArcEndpointGluedSegmentTransfer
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
    (successive_attach :
      ∀ n (hn : n + 1 < pieces.length),
        (pieces[n]).target = (pieces[n + 1]).source)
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
    (piece_relativeInterior_avoids_endpoints :
      ∀ Γ, Γ ∈ pieces →
        Disjoint Γ.relativeInterior
          ({source, target} : Set (EuclideanSpace ℝ (Fin 2)))) :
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
  have htransfer :=
    PolygonalArcEndpointGluedSegmentTransfer pieces successive_attach
  have hpiece_segment_lift := htransfer.1
  have hsegment_localized := htransfer.2
  have hcarrier_eq_pieces :
      edgeSet =
        {p | ∃ Γ : PolygonalArc, Γ ∈ pieces ∧ p ∈ Γ.carrier} := by
    ext p
    constructor
    · intro hp
      rcases hp with ⟨i, hi, hpseg⟩
      rcases hsegment_localized i hi with
        ⟨Γ, hΓ, m, hm, hmatch | hmatch⟩
      · refine ⟨Γ, hΓ, ?_⟩
        rw [Γ.carrier_eq]
        refine ⟨m, hm, ?_⟩
        simpa [edgeSet, hmatch.1, hmatch.2] using hpseg
      · refine ⟨Γ, hΓ, ?_⟩
        rw [Γ.carrier_eq]
        refine ⟨m, hm, ?_⟩
        simpa [edgeSet, hmatch.1, hmatch.2, segment_symm] using hpseg
    · intro hp
      rcases hp with ⟨Γ, hΓ, hpΓ⟩
      rw [Γ.carrier_eq] at hpΓ
      rcases hpΓ with ⟨m, hm, hpseg⟩
      rcases hpiece_segment_lift Γ hΓ m hm with
        ⟨i, hi, hmatch | hmatch⟩
      · refine ⟨i, hi, ?_⟩
        simpa [edgeSet, hmatch.1, hmatch.2] using hpseg
      · refine ⟨i, hi, ?_⟩
        simpa [edgeSet, hmatch.1, hmatch.2, segment_symm] using hpseg
  have hpiece_relativeInterior_subset :
      ∀ Γ, Γ ∈ pieces →
        Γ.relativeInterior ⊆
          edgeSet \ ({source, target} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro Γ hΓ p hp
    have hp_carrier : p ∈ Γ.carrier := by
      have hp' := hp
      rw [Γ.relativeInterior_eq] at hp'
      exact hp'.1
    have hp_edge : p ∈ edgeSet := by
      rw [hcarrier_eq_pieces]
      exact ⟨Γ, hΓ, hp_carrier⟩
    have hp_not : p ∉ ({source, target} : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro hp_endpoint
      exact (Set.disjoint_left.mp
        (piece_relativeInterior_avoids_endpoints Γ hΓ) hp) hp_endpoint
    exact ⟨hp_edge, hp_not⟩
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
        exact hcarrier_eq_pieces)
      (piece_relativeInterior_subset := by
        intro Γ hΓ p hp
        exact hpiece_relativeInterior_subset Γ hΓ hp)
      (piece_segment_lift := by
        intro Γ hΓ m hm
        simpa using hpiece_segment_lift Γ hΓ m hm)
      (segment_localized := by
        intro i hi
        simpa using hsegment_localized i hi) with
    ⟨Γ, hvertices, hΓsource, hΓtarget, hcarrier, hrelativeInterior,
      hpiece_subset, hpiece_lift, hsegment_localized⟩
  exact ⟨Γ, hvertices, hΓsource, hΓtarget, hcarrier, hrelativeInterior,
    hpiece_subset, hpiece_lift, hsegment_localized⟩
