import Mathlib.Tactic
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarLocalTopologyDataExists
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointCaps
import Tablet.PolygonalArcCollarVertexLocalPieceDataExists
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcInitialEndpointLeftCone
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcTerminalEndpointLeftCone

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones]
lemma PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones (γ : PolygonalArc)
    {η : ℝ} (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments)
    (compatibleTubes :
      PolygonalArcCollarCompatibleOrientedTubeData γ controlRadii middleSegments
        forbiddenMargins)
    (r₀ r₁ K₀ K₁ : ℝ) :
    0 < r₀ →
      0 < r₁ →
        0 < K₀ →
          0 < K₁ →
            let hsource : 0 < γ.vertices.length := by
              have hlen := γ.length_ge_two
              omega
            let hfirst : 0 + 1 < γ.vertices.length := by
              have hlen := γ.length_ge_two
              omega
            let itarget : ℕ := γ.vertices.length - 1
            let htarget : itarget < γ.vertices.length := by
              have hlen := γ.length_ge_two
              dsimp [itarget]
              omega
            let jlast : ℕ := γ.vertices.length - 2
            let hlast : jlast + 1 < γ.vertices.length := by
              have hlen := γ.length_ge_two
              dsimp [jlast]
              omega
            controlRadii.radius ⟨0, hsource⟩ < r₀ →
              controlRadii.radius ⟨itarget, htarget⟩ < r₁ →
                compatibleTubes.initialConeBound 0 hfirst < K₀ →
                  compatibleTubes.terminalConeBound jlast hlast < K₁ →
                    (∀ i : Fin γ.vertices.length, i.1 ≠ 0 →
                      Disjoint
                        (Metric.ball γ.vertices[i.1] (controlRadii.radius i))
                        (Metric.ball γ.source r₀)) →
                      (∀ i : Fin γ.vertices.length,
                        i.1 + 1 ≠ γ.vertices.length →
                          Disjoint
                            (Metric.ball γ.vertices[i.1] (controlRadii.radius i))
                            (Metric.ball γ.target r₁)) →
                        ∃ vertexLocalPieces :
                            PolygonalArcCollarVertexLocalPieceData γ controlRadii
                              middleSegments forbiddenMargins
                              compatibleTubes.orientedTubes.toPolygonalArcCollarSeparatedTubeData,
                          ∃ localSideData :
                            PolygonalArcCollarLocalSideData γ controlRadii
                              middleSegments forbiddenMargins compatibleTubes.orientedTubes
                              vertexLocalPieces,
                            γ.source ∉ localSideData.vertexCollar ⟨0, hsource⟩ ∧
                              γ.target ∉ localSideData.vertexCollar ⟨itarget, htarget⟩ ∧
                                (localSideData.vertexCollar ⟨0, hsource⟩ \
                                    γ.relativeInterior ⊆
                                  PolygonalArcInitialEndpointCone γ r₀ K₀) ∧
                                  (localSideData.vertexCollar ⟨itarget, htarget⟩ \
                                      γ.relativeInterior ⊆
                                    PolygonalArcTerminalEndpointCone γ r₁ K₁) ∧
                                    (∀ i : Fin γ.vertices.length, i.1 ≠ 0 →
                                      Disjoint (localSideData.vertexCollar i)
                                        (Metric.ball γ.source r₀)) ∧
                                      (∀ i : Fin γ.vertices.length,
                                        i.1 + 1 ≠ γ.vertices.length →
                                          Disjoint (localSideData.vertexCollar i)
                                            (Metric.ball γ.target r₁)) ∧
                                        localSideData.leftSidePiece ⟨0, hsource⟩ ⊆
                                          PolygonalArcInitialEndpointLeftCone γ r₀ K₀ ∧
                                          localSideData.leftSidePiece
                                              ⟨itarget, htarget⟩ ⊆
                                            PolygonalArcTerminalEndpointLeftCone γ r₁ K₁ := by
-- BODY
  intro hr₀ hr₁ hK₀ hK₁
  dsimp
  intro hρ0_lt hρT_lt hKinit_lt hKterm_lt hsourceBalls htargetBalls
  rcases PolygonalArcCollarLocalSideDataExistsWithEndpointCaps γ controlRadii
      middleSegments forbiddenMargins compatibleTubes r₀ r₁ K₀ K₁
      hr₀ hr₁ hK₀ hK₁ hρ0_lt hρT_lt hKinit_lt hKterm_lt
      hsourceBalls htargetBalls with
    ⟨vertexLocalPieces, localSideData, hsource_omit, htarget_omit,
      hsource_cone, htarget_cone, hsource_disjoint, htarget_disjoint⟩
  refine
    ⟨vertexLocalPieces, localSideData, hsource_omit, htarget_omit,
      hsource_cone, htarget_cone, hsource_disjoint, htarget_disjoint, ?_, ?_⟩
  · sorry
  · sorry
