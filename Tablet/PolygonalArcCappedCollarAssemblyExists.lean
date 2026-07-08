import Mathlib.Tactic
import Tablet.PolygonalArcCollarCompatibleOrientedTubeData
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadii
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcCollarLocalSideDataExists
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointCaps
import Tablet.PolygonalArcCollarLocalTopologyDataExists
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentData
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcCollarVertexLocalPieceDataExists
import Tablet.PolygonalArcEndpointDiskCappedTaperChartTransport
import Tablet.PolygonalArcEndpointIsolation
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcInitialEndpointCone
import Tablet.PolygonalArcInitialEndpointSegmentLength
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalArcTerminalEndpointCone
import Tablet.PolygonalArcTerminalEndpointSegmentLength
import Tablet.PolygonalArcVertexNonincidentSegmentSeparation
import Tablet.PlanarRot90ConeAvoidsRay
import Tablet.PlanarRot90SameSideConesDisjoint
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcCappedCollarAssemblyExists]
lemma PolygonalArcCappedCollarAssemblyExists (γ : PolygonalArc)
    (η r₀ r₁ K₀ K₁ : ℝ) :
    0 < η →
      PolygonalArcEndpointIsolation γ r₀ r₁ →
        0 < K₀ →
          0 < K₁ →
              ∃ S : PolygonalSideStrips γ,
                γ.source ∉ S.collar ∧
                  γ.target ∉ S.collar ∧
                    ((S.collar ∩ Metric.ball γ.source r₀) \
                        γ.relativeInterior ⊆
                      PolygonalArcInitialEndpointCone γ r₀ K₀) ∧
                      ((S.collar ∩ Metric.ball γ.target r₁) \
                          γ.relativeInterior ⊆
                        PolygonalArcTerminalEndpointCone γ r₁ K₁) ∧
                        ∀ z ∈ S.collar, ∃ p ∈ γ.carrier, dist z p < η := by
-- BODY
  intro hη hIso hK₀ hK₁
  sorry
