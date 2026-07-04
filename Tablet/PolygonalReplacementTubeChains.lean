import Tablet.PolygonalReplacementTubeChainData
import Tablet.PolygonalReplacementBoundaryPointDataExists
import Tablet.PolygonalReplacementBoundaryPointParametersExist
import Tablet.PolygonalReplacementEdgeBoundaryEndpointDataExists
import Tablet.PolygonalReplacementResidualPieceData
import Tablet.GeometricArcCarrierCompact
import Tablet.PolygonalReplacementOutsideControlDisksDistinctEdgesDisjoint
import Tablet.PolygonalReplacementStraightSegmentDisjointCutOrder
import Tablet.PolygonalReplacementEndpointBoundaryParamOrder
import Tablet.PolygonalReplacementEndpointDeletedIntervals
import Tablet.PolygonalReplacementIntersectionCenterEndpointParamOrder
import Tablet.PolygonalReplacementIntersectionDiskCutOrder
import Tablet.PolygonalReplacementIntersectionCutOpenBallIff
import Tablet.PolygonalReplacementPerEdgeCutSequence
import Tablet.PolygonalReplacementRetainedParameterIntervals
import Tablet.PolygonalReplacementResidualPieceSkeleton
import Tablet.PolygonalReplacementRetainedIntervalVertexDiskAvoidance
import Tablet.PolygonalReplacementRetainedIntervalIntersectionDiskComplement
import Tablet.PolygonalReplacementResidualIntervalPieceBasicDataExists
import Tablet.PolygonalReplacementResidualIntervalPieceControlComplement
import Tablet.PolygonalReplacementResidualIntervalPieceBoundaryFields
import Tablet.PolygonalReplacementResidualIntervalPieceEndpointBoundaryAlternatives
import Tablet.PolygonalReplacementResidualIntervalPieceVertexAttachment
import Tablet.PolygonalReplacementResidualIntervalPieceIntersectionAttachment
import Tablet.PolygonalReplacementResidualIntervalPiecesPairwiseDisjoint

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
  let sourceBoundaryParam : G.edgeFinset → Set.Icc (0 : ℝ) 1 := fun e =>
    Classical.choose (ExistsUnique.exists (sourceBoundary_parameter_unique e))
  let targetBoundaryParam : G.edgeFinset → Set.Icc (0 : ℝ) 1 := fun e =>
    Classical.choose (ExistsUnique.exists (targetBoundary_parameter_unique e))
  have sourceBoundaryParam_eq :
      ∀ e, edgeParam e (sourceBoundaryParam e) =
        edgeBoundaryEndpoints.sourceBoundaryPoint e := by
    intro e
    exact
      Classical.choose_spec
        (ExistsUnique.exists (sourceBoundary_parameter_unique e))
  have targetBoundaryParam_eq :
      ∀ e, edgeParam e (targetBoundaryParam e) =
        edgeBoundaryEndpoints.targetBoundaryPoint e := by
    intro e
    exact
      Classical.choose_spec
        (ExistsUnique.exists (targetBoundary_parameter_unique e))
  have endpoint_deleted_intervals :
      (∀ e, sourceBoundaryParam e < targetBoundaryParam e) ∧
        (∀ e (u : Set.Icc (0 : ℝ) 1), u ≤ sourceBoundaryParam e →
          edgeParam e u ∈
            Metric.closedBall
              (D.vertexPlacement (edgeBoundaryEndpoints.edgeSourceVertex e))
              (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeSourceVertex e))) ∧
        (∀ e (u : Set.Icc (0 : ℝ) 1), targetBoundaryParam e ≤ u →
          edgeParam e u ∈
            Metric.closedBall
              (D.vertexPlacement (edgeBoundaryEndpoints.edgeTargetVertex e))
              (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeTargetVertex e))) ∧
        (∀ e (u : Set.Icc (0 : ℝ) 1), sourceBoundaryParam e ≤ u →
          u ≤ targetBoundaryParam e →
            edgeParam e u ∉
              Metric.ball
                (D.vertexPlacement (edgeBoundaryEndpoints.edgeSourceVertex e))
                (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeSourceVertex e))) ∧
        (∀ e (u : Set.Icc (0 : ℝ) 1), sourceBoundaryParam e ≤ u →
          u ≤ targetBoundaryParam e →
            edgeParam e u ∉
              Metric.ball
                (D.vertexPlacement (edgeBoundaryEndpoints.edgeTargetVertex e))
                (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeTargetVertex e))) :=
    PolygonalReplacementEndpointDeletedIntervals G D controlDisks boundaryPoints
      edgeBoundaryEndpoints edgeParam edgeParam_spec sourceBoundaryParam
      targetBoundaryParam sourceBoundaryParam_eq targetBoundaryParam_eq
  have source_prefix_closed_vertexDisk :
      ∀ e (u : Set.Icc (0 : ℝ) 1), u ≤ sourceBoundaryParam e →
        edgeParam e u ∈
          Metric.closedBall
            (D.vertexPlacement (edgeBoundaryEndpoints.edgeSourceVertex e))
            (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeSourceVertex e)) :=
    endpoint_deleted_intervals.2.1
  have target_suffix_closed_vertexDisk :
      ∀ e (u : Set.Icc (0 : ℝ) 1), targetBoundaryParam e ≤ u →
        edgeParam e u ∈
          Metric.closedBall
            (D.vertexPlacement (edgeBoundaryEndpoints.edgeTargetVertex e))
            (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeTargetVertex e)) :=
    endpoint_deleted_intervals.2.2.1
  have middle_avoids_source_vertexDisk :
      ∀ e (u : Set.Icc (0 : ℝ) 1), sourceBoundaryParam e ≤ u →
        u ≤ targetBoundaryParam e →
          edgeParam e u ∉
            Metric.ball
              (D.vertexPlacement (edgeBoundaryEndpoints.edgeSourceVertex e))
              (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeSourceVertex e)) :=
    endpoint_deleted_intervals.2.2.2.1
  have middle_avoids_target_vertexDisk :
      ∀ e (u : Set.Icc (0 : ℝ) 1), sourceBoundaryParam e ≤ u →
        u ≤ targetBoundaryParam e →
          edgeParam e u ∉
            Metric.ball
              (D.vertexPlacement (edgeBoundaryEndpoints.edgeTargetVertex e))
              (controlDisks.vertexRadius (edgeBoundaryEndpoints.edgeTargetVertex e)) :=
    endpoint_deleted_intervals.2.2.2.2
  have intersectionCenterParam_exists :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset},
        x.1 ∈ D.edgeRelativeInterior e →
          ∃ t : Set.Icc (0 : ℝ) 1,
            edgeParam e t = x.1 ∧ 0 < t.1 ∧ t.1 < 1 := by
    intro x e hx
    rcases edgeParam_spec e with ⟨_hcont, _hinj, _hsource, _htarget,
      _hcarrier, hrel⟩
    rw [hrel] at hx
    rcases hx with ⟨t, ht⟩
    exact ⟨⟨t.1, ⟨le_of_lt t.2.1, le_of_lt t.2.2⟩⟩, ht,
      t.2.1, t.2.2⟩
  let intersectionCenterParam :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset},
        x.1 ∈ D.edgeRelativeInterior e → Set.Icc (0 : ℝ) 1 := fun {x} {e} hx =>
    Classical.choose (intersectionCenterParam_exists (x := x) (e := e) hx)
  have intersectionCenterParam_eq :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e),
          edgeParam e (intersectionCenterParam hx) = x.1 := by
    intro x e hx
    exact (Classical.choose_spec
      (intersectionCenterParam_exists (x := x) (e := e) hx)).1
  have intersectionCenterParam_interior :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e),
          0 < (intersectionCenterParam hx).1 ∧
            (intersectionCenterParam hx).1 < 1 := by
    intro x e hx
    exact (Classical.choose_spec
      (intersectionCenterParam_exists (x := x) (e := e) hx)).2
  have endpointAndCenterParam_order :
      (∀ e, sourceBoundaryParam e < targetBoundaryParam e) ∧
        ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
          (hx : x.1 ∈ D.edgeRelativeInterior e),
            sourceBoundaryParam e < intersectionCenterParam hx ∧
              intersectionCenterParam hx < targetBoundaryParam e :=
    PolygonalReplacementIntersectionCenterEndpointParamOrder G D controlDisks
      boundaryPoints edgeBoundaryEndpoints edgeParam edgeParam_spec sourceBoundaryParam
      targetBoundaryParam sourceBoundaryParam_eq targetBoundaryParam_eq
      intersectionCenterParam intersectionCenterParam_eq
  have sourceBoundaryParam_lt_targetBoundaryParam :
      ∀ e, sourceBoundaryParam e < targetBoundaryParam e :=
    endpoint_deleted_intervals.1
  have intersectionCenterParam_between_endpoint_params :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e),
          sourceBoundaryParam e < intersectionCenterParam hx ∧
            intersectionCenterParam hx < targetBoundaryParam e :=
    endpointAndCenterParam_order.2
  obtain ⟨intersectionLeftParam, intersectionRightParam,
      intersection_cut_order, intersection_cut_boundary,
      intersection_cut_boundary_exhaustive, intersection_cut_closedDisk,
      intersection_cut_ordered_by_centers⟩ :=
    PolygonalReplacementIntersectionDiskCutOrder G D controlDisks boundaryPoints
      edgeBoundaryEndpoints edgeParam edgeParam_spec boundaryPoint_parameter_unique
      sourceBoundaryParam targetBoundaryParam sourceBoundaryParam_eq
      targetBoundaryParam_eq intersectionCenterParam intersectionCenterParam_eq
      intersectionCenterParam_between_endpoint_params
  have perEdge_cut_sequences :=
    PolygonalReplacementPerEdgeCutSequence G D controlDisks boundaryPoints
      edgeBoundaryEndpoints edgeParam sourceBoundaryParam targetBoundaryParam
      sourceBoundaryParam_eq targetBoundaryParam_eq intersectionCenterParam
      intersectionCenterParam_eq intersectionCenterParam_between_endpoint_params
      intersectionLeftParam intersectionRightParam intersection_cut_order
      intersection_cut_closedDisk intersection_cut_ordered_by_centers
  have source_lt_intersectionLeft :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e),
          sourceBoundaryParam e < intersectionLeftParam hx := by
    intro x e hx
    rcases perEdge_cut_sequences e with
      ⟨cuts, _cuts_nodup, cuts_mem, _center_strict, hsource_left,
        _hcut_order, _hright_target, _hconsec⟩
    exact hsource_left ⟨x, hx⟩ (cuts_mem ⟨x, hx⟩)
  have intersectionRight_lt_target :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e),
          intersectionRightParam hx < targetBoundaryParam e := by
    intro x e hx
    rcases perEdge_cut_sequences e with
      ⟨cuts, _cuts_nodup, cuts_mem, _center_strict, _hsource_left,
        _hcut_order, hright_target, _hconsec⟩
    exact hright_target ⟨x, hx⟩ (cuts_mem ⟨x, hx⟩)
  have intersection_open_ball_iff_cut_interval :
      ∀ {x : {p // p ∈ D.intersectionPoints}} {e : G.edgeFinset}
        (hx : x.1 ∈ D.edgeRelativeInterior e)
        (u : Set.Icc (0 : ℝ) 1),
          sourceBoundaryParam e ≤ u →
            u ≤ targetBoundaryParam e →
              (edgeParam e u ∈
                  Metric.ball x.1 (controlDisks.intersectionRadius x) ↔
                intersectionLeftParam hx < u ∧
                  u < intersectionRightParam hx) :=
    PolygonalReplacementIntersectionCutOpenBallIff G D controlDisks
      boundaryPoints edgeBoundaryEndpoints edgeParam edgeParam_spec
      sourceBoundaryParam targetBoundaryParam sourceBoundaryParam_eq
      targetBoundaryParam_eq intersectionCenterParam
      intersectionLeftParam intersectionRightParam intersection_cut_order
      intersection_cut_boundary intersection_cut_boundary_exhaustive
      intersection_cut_closedDisk
      source_lt_intersectionLeft intersectionRight_lt_target
  have retained_parameter_intervals :
      ∀ e : G.edgeFinset,
        ∃ cuts : List {x : {p // p ∈ D.intersectionPoints} //
            x.1 ∈ D.edgeRelativeInterior e},
          (cuts.Nodup ∧
            (∀ x : {x : {p // p ∈ D.intersectionPoints} //
                x.1 ∈ D.edgeRelativeInterior e}, x ∈ cuts) ∧
            (∀ i j (hi : i < cuts.length) (hj : j < cuts.length), i < j →
              intersectionCenterParam (cuts[i].2) <
                intersectionCenterParam (cuts[j].2)) ∧
            (∀ x : {x : {p // p ∈ D.intersectionPoints} //
                x.1 ∈ D.edgeRelativeInterior e}, x ∈ cuts →
              sourceBoundaryParam e < intersectionLeftParam x.2) ∧
            (∀ x : {x : {p // p ∈ D.intersectionPoints} //
                x.1 ∈ D.edgeRelativeInterior e}, x ∈ cuts →
              intersectionLeftParam x.2 < intersectionCenterParam x.2 ∧
                intersectionCenterParam x.2 < intersectionRightParam x.2) ∧
            (∀ x : {x : {p // p ∈ D.intersectionPoints} //
                x.1 ∈ D.edgeRelativeInterior e}, x ∈ cuts →
              intersectionRightParam x.2 < targetBoundaryParam e) ∧
            (∀ n (hn : n + 1 < cuts.length),
              intersectionRightParam (cuts[n].2) <
                intersectionLeftParam (cuts[n + 1].2)) ∧
            (∀ i j (hi : i < cuts.length) (hj : j < cuts.length), i < j →
              intersectionRightParam (cuts[i].2) <
                intersectionLeftParam (cuts[j].2))) ∧
          ∃ intervals :
              List (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1),
            intervals.length = cuts.length + 1 ∧
              (∀ (n : ℕ) (a b : Set.Icc (0 : ℝ) 1),
                intervals[n]? = some (a, b) → a < b) ∧
              intervals.head?.map Prod.fst = some (sourceBoundaryParam e) ∧
              intervals.getLast?.map Prod.snd = some (targetBoundaryParam e) ∧
              (∀ (n : ℕ) (hn : n < cuts.length),
                intervals[n]?.map Prod.snd =
                    some (intersectionLeftParam (cuts[n].2)) ∧
                  intervals[n + 1]?.map Prod.fst =
                      some (intersectionRightParam (cuts[n].2)) ∧
                    intersectionLeftParam (cuts[n].2) <
                        intersectionCenterParam (cuts[n].2) ∧
                      intersectionCenterParam (cuts[n].2) <
                        intersectionRightParam (cuts[n].2)) := by
    intro e
    rcases perEdge_cut_sequences e with
      ⟨cuts, cuts_nodup, cuts_mem, center_strict, hsource_left,
        hcut_order, hright_target, hconsec⟩
    have cut_interval_order :
        ∀ i j (hi : i < cuts.length) (hj : j < cuts.length), i < j →
          intersectionRightParam (cuts[i].2) <
            intersectionLeftParam (cuts[j].2) := by
      intro i j hi hj hij
      have hcuts_ne : cuts[i] ≠ cuts[j] := by
        intro hcuts_eq
        have hidx : i = j := (List.Nodup.getElem_inj_iff cuts_nodup).mp hcuts_eq
        omega
      have hpoints_ne : (cuts[i]).1 ≠ (cuts[j]).1 := by
        intro hpoints_eq
        exact hcuts_ne (Subtype.ext hpoints_eq)
      exact intersection_cut_ordered_by_centers (cuts[i].2) (cuts[j].2)
        hpoints_ne (center_strict i j hi hj hij)
    refine ⟨cuts, ?_, ?_⟩
    · exact ⟨cuts_nodup, cuts_mem, center_strict, hsource_left, hcut_order,
        hright_target, hconsec, cut_interval_order⟩
    · exact
      PolygonalReplacementRetainedParameterIntervals
        (sourceBoundaryParam e) (targetBoundaryParam e) cuts
        (fun x => intersectionLeftParam x.2)
        (fun x => intersectionCenterParam x.2)
        (fun x => intersectionRightParam x.2)
        (sourceBoundaryParam_lt_targetBoundaryParam e)
        hsource_left hcut_order hright_target hconsec
  obtain ⟨residualPieceSkeleton⟩ :=
    PolygonalReplacementResidualPieceSkeleton G D sourceBoundaryParam
      targetBoundaryParam intersectionCenterParam intersectionLeftParam
      intersectionRightParam retained_parameter_intervals
  have retained_interval_skeleton_consecutive_gaps :
      ∀ e n (hn : n + 1 <
          (residualPieceSkeleton.edgePieceOrder e).length),
        residualPieceSkeleton.targetParam
            ((residualPieceSkeleton.edgePieceOrder e)[n]) <
          residualPieceSkeleton.sourceParam
            ((residualPieceSkeleton.edgePieceOrder e)[n + 1]) := by
    intro e n hn
    exact residualPieceSkeleton.edgePieceOrder_consecutive_param_order e n hn
  have retained_interval_skeleton_avoids_vertex_disks :
      ∀ i (u : Set.Icc (0 : ℝ) 1),
        residualPieceSkeleton.sourceParam i ≤ u →
          u ≤ residualPieceSkeleton.targetParam i →
            ∀ v : V,
              edgeParam (residualPieceSkeleton.owner i) u ∉
                Metric.ball (D.vertexPlacement v) (controlDisks.vertexRadius v) :=
    PolygonalReplacementRetainedIntervalVertexDiskAvoidance G D controlDisks
      boundaryPoints edgeBoundaryEndpoints edgeParam edgeParam_spec
      sourceBoundaryParam targetBoundaryParam residualPieceSkeleton
      middle_avoids_source_vertexDisk middle_avoids_target_vertexDisk
  have retained_interval_intersection_disk_complement :=
    PolygonalReplacementRetainedIntervalIntersectionDiskComplement G D
      controlDisks edgeParam edgeParam_spec sourceBoundaryParam
      targetBoundaryParam intersectionCenterParam intersectionLeftParam
      intersectionRightParam intersection_open_ball_iff_cut_interval
      residualPieceSkeleton
  have retained_interval_skeleton_avoids_intersection_disks :
      ∀ i (u : Set.Icc (0 : ℝ) 1),
        residualPieceSkeleton.sourceParam i ≤ u →
          u ≤ residualPieceSkeleton.targetParam i →
            ∀ x : {q // q ∈ D.intersectionPoints},
              edgeParam (residualPieceSkeleton.owner i) u ∉
                Metric.ball x.1 (controlDisks.intersectionRadius x) :=
    retained_interval_intersection_disk_complement.1
  have retained_interval_skeleton_intersection_disk_coverage :
      ∀ e (u : Set.Icc (0 : ℝ) 1),
        sourceBoundaryParam e ≤ u →
          u ≤ targetBoundaryParam e →
            (∀ x : {q // q ∈ D.intersectionPoints},
              edgeParam e u ∉
                Metric.ball x.1 (controlDisks.intersectionRadius x)) →
              ∃ i, residualPieceSkeleton.owner i = e ∧
                residualPieceSkeleton.sourceParam i ≤ u ∧
                  u ≤ residualPieceSkeleton.targetParam i :=
    retained_interval_intersection_disk_complement.2.1
  have retained_interval_skeleton_interval_image_avoids_intersection_disks :
      ∀ i (x : {q // q ∈ D.intersectionPoints}),
        Disjoint
          (edgeParam (residualPieceSkeleton.owner i) ''
            Set.Icc (residualPieceSkeleton.sourceParam i)
              (residualPieceSkeleton.targetParam i))
          (Metric.ball x.1 (controlDisks.intersectionRadius x)) :=
    retained_interval_intersection_disk_complement.2.2.1
  have retained_interval_skeleton_intersection_disk_image_coverage :
      ∀ e (u : Set.Icc (0 : ℝ) 1),
        sourceBoundaryParam e ≤ u →
          u ≤ targetBoundaryParam e →
            (∀ x : {q // q ∈ D.intersectionPoints},
              edgeParam e u ∉
                Metric.ball x.1 (controlDisks.intersectionRadius x)) →
              ∃ i, residualPieceSkeleton.owner i = e ∧
                edgeParam e u ∈
                  edgeParam (residualPieceSkeleton.owner i) ''
                    Set.Icc (residualPieceSkeleton.sourceParam i)
                      (residualPieceSkeleton.targetParam i) :=
    retained_interval_intersection_disk_complement.2.2.2
  obtain ⟨residualPieceBasic,
      residualPiece_basic_cert,
      residualPiece_basic_avoids_vertex_disk_interiors,
      residualPiece_basic_avoids_intersection_disk_interiors,
      residualPiece_basic_remaining_arc_covered⟩ :=
    PolygonalReplacementResidualIntervalPieceControlComplement G D controlDisks
      boundaryPoints edgeBoundaryEndpoints edgeParam edgeParam_spec
      sourceBoundaryParam targetBoundaryParam sourceBoundaryParam_eq
      targetBoundaryParam_eq sourceBoundaryParam_lt_targetBoundaryParam
      source_prefix_closed_vertexDisk target_suffix_closed_vertexDisk
      middle_avoids_source_vertexDisk middle_avoids_target_vertexDisk
      intersectionCenterParam intersectionCenterParam_eq
      intersectionCenterParam_interior intersectionLeftParam
      intersectionRightParam intersection_open_ball_iff_cut_interval
      residualPieceSkeleton
  obtain ⟨residualPieceBasicToSkeleton,
      residualPieceBasic_owner_eq_skeleton,
      residualPieceBasic_sourceParam_eq_skeleton,
      residualPieceBasic_targetParam_eq_skeleton,
      residualPieceBasic_source_eq_skeleton,
      residualPieceBasic_target_eq_skeleton,
      residualPieceBasic_originalPiece_eq_skeleton,
      residualPieceBasic_edgePieceOrder_eq_skeleton⟩ :=
    residualPiece_basic_cert
  have residualPiece_basic_interval_geometry :
      ∀ i : residualPieceBasic.pieceIndex,
        residualPieceBasic.sourceParam i < residualPieceBasic.targetParam i ∧
          residualPieceBasic.source i =
            residualPieceBasic.edgeParam (residualPieceBasic.owner i)
              (residualPieceBasic.sourceParam i) ∧
            residualPieceBasic.target i =
              residualPieceBasic.edgeParam (residualPieceBasic.owner i)
                (residualPieceBasic.targetParam i) ∧
              residualPieceBasic.originalPiece i =
                residualPieceBasic.edgeParam (residualPieceBasic.owner i) ''
                  Set.Icc (residualPieceBasic.sourceParam i)
                    (residualPieceBasic.targetParam i) := by
    intro i
    exact ⟨residualPieceBasic.sourceParam_lt_targetParam i,
      residualPieceBasic.source_eq_edgeParam i,
      residualPieceBasic.target_eq_edgeParam i,
      residualPieceBasic.originalPiece_eq_parameter_interval i⟩
  have residualPiece_basic_compact_embedded :
      ∀ i : residualPieceBasic.pieceIndex,
        IsCompact (residualPieceBasic.originalPiece i) ∧
          residualPieceBasic.originalPiece i ⊆
            D.edgeCarrier (residualPieceBasic.owner i) ∧
          residualPieceBasic.source i ∈ residualPieceBasic.originalPiece i ∧
            residualPieceBasic.target i ∈ residualPieceBasic.originalPiece i ∧
              residualPieceBasic.source i ≠ residualPieceBasic.target i := by
    intro i
    exact ⟨residualPieceBasic.originalPiece_compact i,
      residualPieceBasic.originalPiece_subset_owner i,
      residualPieceBasic.source_mem_originalPiece i,
      residualPieceBasic.target_mem_originalPiece i,
      residualPieceBasic.source_ne_target i⟩
  have residualPiece_ordered_consecutive_gaps :
      ∀ e n (hn : n + 1 < (residualPieceBasic.edgePieceOrder e).length),
        residualPieceBasic.targetParam ((residualPieceBasic.edgePieceOrder e)[n]) <
          residualPieceBasic.sourceParam
            ((residualPieceBasic.edgePieceOrder e)[n + 1]) := by
    intro e n hn
    exact residualPieceBasic.edgePieceOrder_consecutive_param_order e n hn
  obtain ⟨residualPiece_edgePieceOrder_first_source_boundary,
      residualPiece_edgePieceOrder_last_target_boundary,
      residualPiece_edgePieceOrder_consecutive_intersection_parameter_order,
      residualPiece_edgePieceOrder_intersection_between_parameter_order,
      residualPiece_edgePieceOrder_consecutive_intersection,
      residualPiece_edgePieceOrder_intersection_between⟩ :=
    PolygonalReplacementResidualIntervalPieceBoundaryFields G D controlDisks
      boundaryPoints edgeBoundaryEndpoints edgeParam sourceBoundaryParam
      targetBoundaryParam sourceBoundaryParam_eq targetBoundaryParam_eq
      intersectionCenterParam intersectionLeftParam intersectionRightParam
      intersection_cut_boundary residualPieceSkeleton residualPieceBasic
      residualPieceBasicToSkeleton residualPieceBasic_owner_eq_skeleton
      residualPieceBasic_sourceParam_eq_skeleton
      residualPieceBasic_targetParam_eq_skeleton
      residualPieceBasic_source_eq_skeleton
      residualPieceBasic_target_eq_skeleton
      residualPieceBasic_edgePieceOrder_eq_skeleton
  obtain ⟨residualPiece_basic_source_on_control_boundary,
      residualPiece_basic_target_on_control_boundary⟩ :=
    PolygonalReplacementResidualIntervalPieceEndpointBoundaryAlternatives G D
      controlDisks boundaryPoints edgeBoundaryEndpoints residualPieceBasic
      residualPiece_edgePieceOrder_first_source_boundary
      residualPiece_edgePieceOrder_last_target_boundary
      residualPiece_edgePieceOrder_consecutive_intersection
  have residualPiece_basic_vertex_boundary_attached :
      ∀ ⦃v e p⦄,
        v ∈ e.1 →
          p ∈ Metric.sphere (D.vertexPlacement v) (controlDisks.vertexRadius v) →
            p ∈ D.edgeCarrier e →
              ∃! i : residualPieceBasic.pieceIndex,
                residualPieceBasic.owner i = e ∧
                  (residualPieceBasic.source i = p ∨
                    residualPieceBasic.target i = p) :=
    PolygonalReplacementResidualIntervalPieceVertexAttachment G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceBasic
      residualPiece_edgePieceOrder_first_source_boundary
      residualPiece_edgePieceOrder_last_target_boundary
      residualPiece_edgePieceOrder_consecutive_intersection
  have residualPiece_basic_intersection_boundary_attached :
      ∀ ⦃x : {p // p ∈ D.intersectionPoints}⦄ ⦃e p⦄,
        x.1 ∈ D.edgeRelativeInterior e →
          p ∈ Metric.sphere x.1 (controlDisks.intersectionRadius x) →
            p ∈ D.edgeCarrier e →
              ∃! i : residualPieceBasic.pieceIndex,
                residualPieceBasic.owner i = e ∧
                  (residualPieceBasic.source i = p ∨
                    residualPieceBasic.target i = p) :=
    PolygonalReplacementResidualIntervalPieceIntersectionAttachment G D
      controlDisks boundaryPoints edgeBoundaryEndpoints edgeParam
      sourceBoundaryParam targetBoundaryParam intersectionCenterParam
      intersectionLeftParam intersectionRightParam intersection_cut_boundary
      intersection_cut_boundary_exhaustive residualPieceSkeleton
      residualPieceBasic residualPieceBasicToSkeleton
      residualPieceBasic_owner_eq_skeleton
      residualPieceBasic_sourceParam_eq_skeleton
      residualPieceBasic_targetParam_eq_skeleton
      residualPieceBasic_source_eq_skeleton
      residualPieceBasic_target_eq_skeleton
      residualPieceBasic_edgePieceOrder_eq_skeleton
      residualPiece_edgePieceOrder_first_source_boundary
      residualPiece_edgePieceOrder_last_target_boundary
  have residualPiece_basic_originalPieces_pairwise_disjoint :
      ∀ ⦃i j : residualPieceBasic.pieceIndex⦄, i ≠ j →
        Disjoint (residualPieceBasic.originalPiece i)
          (residualPieceBasic.originalPiece j) :=
    PolygonalReplacementResidualIntervalPiecesPairwiseDisjoint G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceBasic
      residualPiece_basic_avoids_vertex_disk_interiors
      residualPiece_basic_avoids_intersection_disk_interiors
  sorry
