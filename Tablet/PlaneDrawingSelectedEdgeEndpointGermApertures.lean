import Mathlib.Tactic
import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.PlaneDrawingEndpointLocalGermCover
import Tablet.PlanarRot90ConeAvoidsFiniteRays
import Tablet.PolygonalArcEndpointDiskCappedTaperChartTransport
import Tablet.PolygonalArcEndpointIsolation
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcInitialEndpointCone
import Tablet.PolygonalArcInitialEndpointSegmentLength
import Tablet.PolygonalArcTerminalEndpointCone
import Tablet.PolygonalArcTerminalEndpointSegmentLength

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingSelectedEdgeEndpointGermApertures]
lemma PlaneDrawingSelectedEdgeEndpointGermApertures {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (e : G.edgeFinset) (γ : PolygonalArc) :
    D.edgeArc e = γ →
      ∃ r₀ r₁ K₀ K₁ : ℝ,
        PolygonalArcEndpointIsolation γ r₀ r₁ ∧
          0 < K₀ ∧ 0 < K₁ ∧
            Disjoint (PolygonalArcInitialEndpointCone γ r₀ K₀)
              (OrdinaryDrawingImageWithoutEdge G D e) ∧
              Disjoint (PolygonalArcTerminalEndpointCone γ r₁ K₁)
                (OrdinaryDrawingImageWithoutEdge G D e) := by
-- BODY
  intro hγ
  sorry
