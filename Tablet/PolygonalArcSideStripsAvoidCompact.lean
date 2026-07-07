import Tablet.PolygonalArcCompactAvoidanceScale
import Tablet.PolygonalArcCarrierCompact
import Tablet.PolygonalArcCollarLocalSideDataExists
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleTubeDataExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcCollarControlRadiiExists
import Tablet.PolygonalArcVertexNonincidentSegmentSeparation
import Tablet.PolygonalSideStrips

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcSideStripsAvoidCompact]
lemma PolygonalArcSideStripsAvoidCompact (γ : PolygonalArc)
    (F : Set (EuclideanSpace ℝ (Fin 2))) :
    IsCompact F →
      Disjoint F γ.carrier →
        ∃ S : PolygonalSideStrips γ, Disjoint S.collar F := by
-- BODY
  intro hF hFγ
  have hγcompact : IsCompact γ.carrier := PolygonalArcCarrierCompact γ
  obtain ⟨η, hηpos, hηavoid⟩ := PolygonalArcCompactAvoidanceScale γ F hF hFγ
  obtain ⟨controlRadii⟩ := PolygonalArcCollarControlRadiiExists γ hηpos
  obtain ⟨middleSegments⟩ := PolygonalArcCollarMiddleSegmentDataExists γ controlRadii
  obtain ⟨forbiddenMargins⟩ :=
    PolygonalArcCollarMiddleForbiddenMarginsExists γ controlRadii middleSegments
  obtain ⟨orientedTubes, vertexLocalPieces, hlocalSideData⟩ :=
    PolygonalArcCollarLocalSideDataExists γ controlRadii middleSegments
      forbiddenMargins
  let separatedTubes :
      PolygonalArcCollarSeparatedTubeData γ controlRadii middleSegments
        forbiddenMargins :=
    orientedTubes.toPolygonalArcCollarSeparatedTubeData
  obtain ⟨localSideData⟩ := hlocalSideData
  have hmiddle_tubes_avoid_F :
      ∀ ⦃j : ℕ⦄ (hj : j + 1 < γ.vertices.length) z,
        z ∈ separatedTubes.tube j hj → z ∉ F := by
    intro j hj z hz
    exact hηavoid z (separatedTubes.tube_subset_eta_neighborhood j hj z hz)
  have hvertex_segment_separation :
      ∀ ⦃i j : ℕ⦄, (hi : i < γ.vertices.length) →
        (hj : j + 1 < γ.vertices.length) → i ≠ j → i ≠ j + 1 →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ q, q ∈ segment ℝ γ.vertices[j] γ.vertices[j + 1] →
              δ ≤ dist γ.vertices[i] q := by
    intro i j hi hj hij hijs
    exact PolygonalArcVertexNonincidentSegmentSeparation γ hi hj hij hijs
  sorry
