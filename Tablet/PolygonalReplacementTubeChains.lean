import Tablet.PolygonalReplacementTubeChainData
import Tablet.PolygonalReplacementBoundaryPointDataExists
import Tablet.PolygonalReplacementEdgeBoundaryEndpointDataExists
import Tablet.PolygonalReplacementResidualPieceData
import Tablet.GeometricArcDrawingEdgeCarrierCompact
import Tablet.PolygonalReplacementOutsideControlDisksDistinctEdgesDisjoint

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementTubeChains]
lemma PolygonalReplacementTubeChains {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D) :
    Nonempty (PolygonalReplacementTubeChainData G D controlDisks) := by
-- BODY
  have edgeCarrier_compact :
      ∀ e : G.edgeFinset, IsCompact (D.edgeCarrier e) := by
    intro e
    exact GeometricArcDrawingEdgeCarrierCompact G D e
  have distinct_edge_carriers_disjoint_outside :
      ∀ ⦃e₁ e₂ : G.edgeFinset⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
        e₁ ≠ e₂ →
          p ∈ D.edgeCarrier e₁ →
            p ∈ D.edgeCarrier e₂ →
              (∀ v : V,
                p ∉ Metric.ball (D.vertexPlacement v) (controlDisks.vertexRadius v)) →
                (∀ x : {q // q ∈ D.intersectionPoints},
                  p ∉ Metric.ball x.1 (controlDisks.intersectionRadius x)) →
                  False :=
    PolygonalReplacementOutsideControlDisksDistinctEdgesDisjoint G D controlDisks
  obtain ⟨boundaryPoints⟩ :=
    PolygonalReplacementBoundaryPointDataExists G D controlDisks
  obtain ⟨edgeBoundaryEndpoints⟩ :=
    PolygonalReplacementEdgeBoundaryEndpointDataExists G D controlDisks boundaryPoints
  let ResidualPieceDataType :=
    PolygonalReplacementResidualPieceData G D controlDisks boundaryPoints edgeBoundaryEndpoints
  sorry
