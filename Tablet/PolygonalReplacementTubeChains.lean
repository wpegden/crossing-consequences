import Tablet.PolygonalReplacementTubeChainData
import Tablet.PolygonalReplacementBoundaryPointDataExists
import Tablet.PolygonalReplacementBoundaryPointParametersExist
import Tablet.PolygonalReplacementEdgeBoundaryEndpointDataExists
import Tablet.PolygonalReplacementResidualPieceData
import Tablet.GeometricArcCarrierCompact
import Tablet.PolygonalReplacementOutsideControlDisksDistinctEdgesDisjoint
import Tablet.PolygonalReplacementStraightSegmentDisjointCutOrder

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
    exact (GeometricArcCarrierCompact D e).1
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
  have straightSegment_disjoint_cut_order :=
    @PolygonalReplacementStraightSegmentDisjointCutOrder
  obtain ⟨boundaryPoints⟩ :=
    PolygonalReplacementBoundaryPointDataExists G D controlDisks
  obtain ⟨edgeParam, edgeParam_spec, boundaryPoint_parameter_unique⟩ :=
    PolygonalReplacementBoundaryPointParametersExist G D controlDisks boundaryPoints
  obtain ⟨edgeBoundaryEndpoints⟩ :=
    PolygonalReplacementEdgeBoundaryEndpointDataExists G D controlDisks boundaryPoints
  have sourceBoundary_parameter_unique :
      ∀ e : G.edgeFinset,
        ∃! t : Set.Icc (0 : ℝ) 1,
          edgeParam e t = edgeBoundaryEndpoints.sourceBoundaryPoint e := by
    intro e
    have huniq := boundaryPoint_parameter_unique
      (edgeBoundaryEndpoints.sourceBoundaryIndex e)
    simpa [edgeBoundaryEndpoints.sourceBoundaryIndex_owner e,
      ← edgeBoundaryEndpoints.sourceBoundaryPoint_eq e] using huniq
  have targetBoundary_parameter_unique :
      ∀ e : G.edgeFinset,
        ∃! t : Set.Icc (0 : ℝ) 1,
          edgeParam e t = edgeBoundaryEndpoints.targetBoundaryPoint e := by
    intro e
    have huniq := boundaryPoint_parameter_unique
      (edgeBoundaryEndpoints.targetBoundaryIndex e)
    simpa [edgeBoundaryEndpoints.targetBoundaryIndex_owner e,
      ← edgeBoundaryEndpoints.targetBoundaryPoint_eq e] using huniq
  let ResidualPieceDataType :=
    PolygonalReplacementResidualPieceData G D controlDisks boundaryPoints edgeBoundaryEndpoints
  sorry
