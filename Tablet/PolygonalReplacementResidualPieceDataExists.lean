import Tablet.PolygonalReplacementResidualPieceData
import Tablet.PolygonalReplacementResidualIntervalPieceVertexAttachment
import Tablet.PolygonalReplacementResidualIntervalPieceIntersectionAttachment
import Tablet.PolygonalReplacementResidualIntervalPiecesPairwiseDisjoint

open Classical
noncomputable section

universe u

-- [TABLET NODE: PolygonalReplacementResidualPieceDataExists]
lemma PolygonalReplacementResidualPieceDataExists {V : Type u} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D)
    (boundaryPoints : PolygonalReplacementBoundaryPointData.{u, u} G D controlDisks)
    (edgeEndpoints :
      PolygonalReplacementEdgeBoundaryEndpointData G D controlDisks boundaryPoints)
    (edgeParam :
      (e : G.edgeFinset) → Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (edgeParam_spec :
      ∀ e,
        Continuous (edgeParam e) ∧ Function.Injective (edgeParam e) ∧
          edgeParam e ⟨0, by simp⟩ = D.edgeSource e ∧
            edgeParam e ⟨1, by simp⟩ = D.edgeTarget e ∧
              D.edgeCarrier e = Set.range (edgeParam e) ∧
                D.edgeRelativeInterior e =
                  Set.range (fun t : {t : ℝ // 0 < t ∧ t < 1} =>
                    edgeParam e
                      ⟨t.1, ⟨le_of_lt t.2.1, le_of_lt t.2.2⟩⟩))
    (sourceBoundaryParam targetBoundaryParam :
      G.edgeFinset → Set.Icc (0 : ℝ) 1)
    (sourceBoundaryParam_eq :
      ∀ e, edgeParam e (sourceBoundaryParam e) =
        edgeEndpoints.sourceBoundaryPoint e)
    (targetBoundaryParam_eq :
      ∀ e, edgeParam e (targetBoundaryParam e) =
        edgeEndpoints.targetBoundaryPoint e)
    (sourceBoundaryParam_lt_targetBoundaryParam :
      ∀ e, sourceBoundaryParam e < targetBoundaryParam e)
    (intersectionCenterParam :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset},
        x.1 ∈ D.edgeRelativeInterior e → Set.Icc (0 : ℝ) 1)
    (intersectionCenterParam_eq :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e),
          edgeParam e (intersectionCenterParam hx) = x.1)
    (intersectionCenterParam_interior :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e),
          0 < (intersectionCenterParam hx).1 ∧
            (intersectionCenterParam hx).1 < 1)
    (intersectionLeftParam intersectionRightParam :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset},
        x.1 ∈ D.edgeRelativeInterior e → Set.Icc (0 : ℝ) 1)
    (intersection_cut_boundary :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
          (hx : x.1 ∈ D.edgeRelativeInterior e),
          edgeParam e (intersectionLeftParam hx) ∈
              Metric.sphere x.1 (controlDisks.intersectionRadius x) ∧
            edgeParam e (intersectionLeftParam hx) ∈ D.edgeCarrier e ∧
              edgeParam e (intersectionRightParam hx) ∈
                  Metric.sphere x.1 (controlDisks.intersectionRadius x) ∧
                edgeParam e (intersectionRightParam hx) ∈ D.edgeCarrier e ∧
                  edgeParam e (intersectionLeftParam hx) ≠
                    edgeParam e (intersectionRightParam hx))
    (intersection_cut_boundary_exhaustive :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
          (hx : x.1 ∈ D.edgeRelativeInterior e)
          {p : EuclideanSpace ℝ (Fin 2)},
          p ∈ Metric.sphere x.1 (controlDisks.intersectionRadius x) →
            p ∈ D.edgeCarrier e →
              p = edgeParam e (intersectionLeftParam hx) ∨
                p = edgeParam e (intersectionRightParam hx))
    (S : PolygonalReplacementResidualPieceSkeletonData G D
      sourceBoundaryParam targetBoundaryParam intersectionCenterParam
      intersectionLeftParam intersectionRightParam)
    (B : PolygonalReplacementResidualIntervalPieceBasicData G D controlDisks
        boundaryPoints edgeEndpoints)
    (residualPiece_basic_cert :
      ∃ pieceEquiv : B.pieceIndex ≃ S.pieceIndex,
        (∀ i : B.pieceIndex, B.owner i = S.owner (pieceEquiv i)) ∧
        (∀ i : B.pieceIndex,
          B.sourceParam i = S.sourceParam (pieceEquiv i)) ∧
        (∀ i : B.pieceIndex,
          B.targetParam i = S.targetParam (pieceEquiv i)) ∧
        (∀ i : B.pieceIndex,
          B.source i =
            edgeParam (S.owner (pieceEquiv i))
              (S.sourceParam (pieceEquiv i))) ∧
        (∀ i : B.pieceIndex,
          B.target i =
            edgeParam (S.owner (pieceEquiv i))
              (S.targetParam (pieceEquiv i))) ∧
        (∀ i : B.pieceIndex,
          B.originalPiece i =
            edgeParam (S.owner (pieceEquiv i)) ''
              Set.Icc (S.sourceParam (pieceEquiv i))
                (S.targetParam (pieceEquiv i))) ∧
        (∀ e : G.edgeFinset,
          (B.edgePieceOrder e).map (fun i => pieceEquiv i) =
            S.edgePieceOrder e))
    (originalPiece_avoids_vertex_disk_interiors :
      ∀ i v,
        Disjoint (B.originalPiece i)
          (Metric.ball (D.vertexPlacement v) (controlDisks.vertexRadius v)))
    (originalPiece_avoids_intersection_disk_interiors :
      ∀ i (x : {p // p ∈ D.intersectionPoints}),
        Disjoint (B.originalPiece i)
          (Metric.ball x.1 (controlDisks.intersectionRadius x)))
    (remaining_arc_covered :
      ∀ ⦃e p⦄,
        p ∈ D.edgeCarrier e →
          (∀ v : V,
            p ∉ Metric.ball (D.vertexPlacement v) (controlDisks.vertexRadius v)) →
            (∀ x : {q // q ∈ D.intersectionPoints},
              p ∉ Metric.ball x.1 (controlDisks.intersectionRadius x)) →
              ∃ i : B.pieceIndex, B.owner i = e ∧ p ∈ B.originalPiece i) :
    Nonempty
      (PolygonalReplacementResidualPieceData G D controlDisks boundaryPoints
        edgeEndpoints) := by
-- BODY
  classical
  rcases residualPiece_basic_cert with
    ⟨pieceEquiv, B_owner_eq_skeleton, B_sourceParam_eq_skeleton,
      B_targetParam_eq_skeleton, B_source_eq_skeleton,
      B_target_eq_skeleton, B_originalPiece_eq_skeleton,
      B_edgePieceOrder_eq_skeleton⟩
  have parameter_bounds :=
    PolygonalReplacementResidualPieceSkeletonParameterBounds G
      sourceBoundaryParam targetBoundaryParam S
  obtain ⟨edgePieceOrder_first_source_boundary,
      edgePieceOrder_last_target_boundary,
      edgePieceOrder_consecutive_intersection_parameter_order,
      edgePieceOrder_intersection_between_parameter_order,
      edgePieceOrder_consecutive_intersection,
      edgePieceOrder_intersection_between⟩ :=
    PolygonalReplacementResidualIntervalPieceBoundaryFields G D controlDisks
      boundaryPoints edgeEndpoints edgeParam sourceBoundaryParam
      targetBoundaryParam sourceBoundaryParam_eq targetBoundaryParam_eq
      intersectionCenterParam intersectionLeftParam intersectionRightParam
      intersection_cut_boundary S B pieceEquiv B_owner_eq_skeleton
      B_sourceParam_eq_skeleton B_targetParam_eq_skeleton
      B_source_eq_skeleton B_target_eq_skeleton
      B_edgePieceOrder_eq_skeleton
  obtain ⟨source_on_control_boundary, target_on_control_boundary⟩ :=
    PolygonalReplacementResidualIntervalPieceEndpointBoundaryAlternatives G D
      controlDisks boundaryPoints edgeEndpoints B
      edgePieceOrder_first_source_boundary edgePieceOrder_last_target_boundary
      edgePieceOrder_consecutive_intersection
  have vertex_boundary_attached :
      ∀ ⦃v e p⦄,
        v ∈ e.1 →
          p ∈ Metric.sphere (D.vertexPlacement v) (controlDisks.vertexRadius v) →
            p ∈ D.edgeCarrier e →
              ∃! i : B.pieceIndex, B.owner i = e ∧
                (B.source i = p ∨ B.target i = p) :=
    PolygonalReplacementResidualIntervalPieceVertexAttachment G D controlDisks
      boundaryPoints edgeEndpoints B edgePieceOrder_first_source_boundary
      edgePieceOrder_last_target_boundary edgePieceOrder_consecutive_intersection
  have intersection_boundary_attached :
      ∀ ⦃x : {p // p ∈ D.intersectionPoints}⦄ ⦃e p⦄,
        x.1 ∈ D.edgeRelativeInterior e →
          p ∈ Metric.sphere x.1 (controlDisks.intersectionRadius x) →
            p ∈ D.edgeCarrier e →
              ∃! i : B.pieceIndex, B.owner i = e ∧
                (B.source i = p ∨ B.target i = p) :=
    PolygonalReplacementResidualIntervalPieceIntersectionAttachment G D
      controlDisks boundaryPoints edgeEndpoints edgeParam
      sourceBoundaryParam targetBoundaryParam intersectionCenterParam
      intersectionLeftParam intersectionRightParam intersection_cut_boundary
      intersection_cut_boundary_exhaustive S B pieceEquiv
      B_owner_eq_skeleton B_sourceParam_eq_skeleton
      B_targetParam_eq_skeleton B_source_eq_skeleton B_target_eq_skeleton
      B_edgePieceOrder_eq_skeleton edgePieceOrder_first_source_boundary
      edgePieceOrder_last_target_boundary
  have originalPieces_pairwise_disjoint :
      ∀ ⦃i j : B.pieceIndex⦄, i ≠ j →
        Disjoint (B.originalPiece i) (B.originalPiece j) :=
    PolygonalReplacementResidualIntervalPiecesPairwiseDisjoint G D controlDisks
      boundaryPoints edgeEndpoints B originalPiece_avoids_vertex_disk_interiors
      originalPiece_avoids_intersection_disk_interiors
  refine ⟨?data⟩
  exact
    {
        pieceIndex := B.pieceIndex
        pieceIndex_fintype := B.pieceIndex_fintype
        owner := B.owner
        originalPiece := B.originalPiece
        source := B.source
        target := B.target
        edgeParam := edgeParam
        edgeParam_spec := edgeParam_spec
        sourceBoundaryParam := sourceBoundaryParam
        targetBoundaryParam := targetBoundaryParam
        sourceBoundaryParam_eq := sourceBoundaryParam_eq
        targetBoundaryParam_eq := targetBoundaryParam_eq
        sourceBoundaryParam_lt_targetBoundaryParam :=
          sourceBoundaryParam_lt_targetBoundaryParam
        sourceParam := B.sourceParam
        targetParam := B.targetParam
        sourceParam_lt_targetParam := B.sourceParam_lt_targetParam
        source_eq_edgeParam := by
          intro i
          calc
            B.source i =
                edgeParam (S.owner (pieceEquiv i))
                  (S.sourceParam (pieceEquiv i)) :=
              B_source_eq_skeleton i
            _ = edgeParam (B.owner i) (B.sourceParam i) := by
              rw [← B_owner_eq_skeleton i, ← B_sourceParam_eq_skeleton i]
        target_eq_edgeParam := by
          intro i
          calc
            B.target i =
                edgeParam (S.owner (pieceEquiv i))
                  (S.targetParam (pieceEquiv i)) :=
              B_target_eq_skeleton i
            _ = edgeParam (B.owner i) (B.targetParam i) := by
              rw [← B_owner_eq_skeleton i, ← B_targetParam_eq_skeleton i]
        sourceBoundaryParam_le_sourceParam := by
          intro i
          calc
            sourceBoundaryParam (B.owner i) =
                sourceBoundaryParam (S.owner (pieceEquiv i)) := by
              rw [B_owner_eq_skeleton i]
            _ ≤ S.sourceParam (pieceEquiv i) := parameter_bounds.1 (pieceEquiv i)
            _ = B.sourceParam i := by
              rw [← B_sourceParam_eq_skeleton i]
        targetParam_le_targetBoundaryParam := by
          intro i
          calc
            B.targetParam i = S.targetParam (pieceEquiv i) :=
              B_targetParam_eq_skeleton i
            _ ≤ targetBoundaryParam (S.owner (pieceEquiv i)) :=
              parameter_bounds.2 (pieceEquiv i)
            _ = targetBoundaryParam (B.owner i) := by
              rw [← B_owner_eq_skeleton i]
        originalPiece_eq_parameter_interval := by
          intro i
          calc
            B.originalPiece i =
                edgeParam (S.owner (pieceEquiv i)) ''
                  Set.Icc (S.sourceParam (pieceEquiv i))
                    (S.targetParam (pieceEquiv i)) :=
              B_originalPiece_eq_skeleton i
            _ = edgeParam (B.owner i) ''
                Set.Icc (B.sourceParam i) (B.targetParam i) := by
              rw [← B_owner_eq_skeleton i, ← B_sourceParam_eq_skeleton i,
                ← B_targetParam_eq_skeleton i]
        intersectionCenterParam := intersectionCenterParam
        intersectionCenterParam_eq := intersectionCenterParam_eq
        intersectionCenterParam_interior := intersectionCenterParam_interior
        edgePieceOrder := B.edgePieceOrder
        edgePieceOrder_nonempty := B.edgePieceOrder_nonempty
        edgePieceOrder_nodup := B.edgePieceOrder_nodup
        edgePieceOrder_owner_iff := B.edgePieceOrder_owner_iff
        edgePieceOrder_first_sourceParam := by
          intro e i hhead
          have hheadS :
              (S.edgePieceOrder e).head? = some (pieceEquiv i) := by
            rw [← B_edgePieceOrder_eq_skeleton e]
            simp [hhead]
          calc
            B.sourceParam i = S.sourceParam (pieceEquiv i) :=
              B_sourceParam_eq_skeleton i
            _ = sourceBoundaryParam e :=
              S.edgePieceOrder_first_sourceParam e (pieceEquiv i) hheadS
        edgePieceOrder_last_targetParam := by
          intro e i hlast
          have hlastS :
              (S.edgePieceOrder e).getLast? = some (pieceEquiv i) := by
            rw [← B_edgePieceOrder_eq_skeleton e]
            simp [hlast]
          calc
            B.targetParam i = S.targetParam (pieceEquiv i) :=
              B_targetParam_eq_skeleton i
            _ = targetBoundaryParam e :=
              S.edgePieceOrder_last_targetParam e (pieceEquiv i) hlastS
        edgePieceOrder_consecutive_param_order :=
          B.edgePieceOrder_consecutive_param_order
        edgePieceOrder_consecutive_intersection_parameter_order :=
          edgePieceOrder_consecutive_intersection_parameter_order
        edgePieceOrder_intersection_between_parameter_order :=
          edgePieceOrder_intersection_between_parameter_order
        edgePieceOrder_first_source_boundary :=
          edgePieceOrder_first_source_boundary
        edgePieceOrder_last_target_boundary :=
          edgePieceOrder_last_target_boundary
        edgePieceOrder_consecutive_intersection :=
          edgePieceOrder_consecutive_intersection
        edgePieceOrder_intersection_between :=
          edgePieceOrder_intersection_between
        originalPiece_compact := B.originalPiece_compact
        originalPiece_subset_owner := B.originalPiece_subset_owner
        source_mem_originalPiece := B.source_mem_originalPiece
        target_mem_originalPiece := B.target_mem_originalPiece
        source_ne_target := B.source_ne_target
        source_on_control_boundary := source_on_control_boundary
        target_on_control_boundary := target_on_control_boundary
        remaining_arc_covered := remaining_arc_covered
        vertex_boundary_attached := vertex_boundary_attached
        intersection_boundary_attached := intersection_boundary_attached
        originalPiece_avoids_vertex_disk_interiors :=
          originalPiece_avoids_vertex_disk_interiors
        originalPiece_avoids_intersection_disk_interiors :=
          originalPiece_avoids_intersection_disk_interiors
        originalPieces_pairwise_disjoint := originalPieces_pairwise_disjoint }
