import Tablet.PolygonalReplacementTubeChainData
import Tablet.PolygonalReplacementBoundaryPointDataExists
import Tablet.PolygonalReplacementBoundaryPointParametersExist
import Tablet.PolygonalReplacementEdgeBoundaryEndpointDataExists
import Tablet.PolygonalReplacementEndpointBoundaryParamOrder
import Tablet.PolygonalReplacementEndpointDeletedIntervals
import Tablet.PolygonalReplacementIntersectionCenterEndpointParamOrder
import Tablet.PolygonalReplacementIntersectionDiskCutOrder
import Tablet.PolygonalReplacementIntersectionCutOpenBallIff
import Tablet.PolygonalReplacementPerEdgeCutSequence
import Tablet.PolygonalReplacementRetainedParameterIntervals
import Tablet.PolygonalReplacementStraightSegmentDisjointCutOrder
import Tablet.PolygonalReplacementResidualPieceSkeleton
import Tablet.PolygonalReplacementResidualIntervalPieceBasicDataExists
import Tablet.PolygonalReplacementResidualIntervalPieceControlComplement
import Tablet.PolygonalReplacementResidualPieceDataExists
import Tablet.PolygonalReplacementResidualPieceTubeNeighborhoods
import Tablet.PolygonalReplacementStraightResidualPieceChainInTube
import Tablet.PolygonalReplacementCircularResidualPieceChainInTube
import Tablet.PolygonalReplacementCircularResidualPieceCircleData
import Tablet.PolygonalReplacementCircularEndpointSupportingHalfspace
import Tablet.PolygonalReplacementCircleOutsideNearSupportingCoordinate
import Tablet.PolygonalReplacementSourceEndpointControlDiskNeighborhood
import Tablet.PolygonalReplacementCircularSourceEndpointChordControlFromHalfspace
import Tablet.PolygonalReplacementCircularSourceRetainedPoint
import Tablet.PolygonalReplacementCircularSourceEndpointCenterOrder
import Tablet.PolygonalReplacementCircularSourceRetainedHalfspacePoint
import Tablet.PolygonalReplacementCircularSourceEndpointChordControl
import Tablet.PolygonalReplacementCircularTargetRetainedPoint
import Tablet.PolygonalReplacementCircularTargetEndpointCenterOrder
import Tablet.PolygonalReplacementTargetEndpointControlDiskNeighborhood
import Tablet.PolygonalReplacementCircularTargetRetainedHalfspacePoint
import Tablet.PolygonalReplacementCircularTargetEndpointChordControlFromHalfspace
import Tablet.PolygonalReplacementCircularTargetEndpointChordControl
import Tablet.PolygonalReplacementCircularEndpointChordPair
import Tablet.PolygonalReplacementResidualOriginalPieceClosedBallContactOnlyEndpoint
import Tablet.PolygonalReplacementCircularMiddleSubarcSafeInTube
import Tablet.PolygonalReplacementCircularMiddleSubarcFiniteSafeConvexCover
import Tablet.PolygonalReplacementCircularMiddleSubarcSampledBySafeCover
import Tablet.CircleLineNoThreePoints
import Tablet.CircularOrderedSamplesBasicChordControls
import Tablet.CircularOrderedSamplesNonadjacentChordInteriors
import Tablet.PolygonalArcFromCircularOrderedSamples

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementTubeChains]
lemma PolygonalReplacementTubeChains {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D) :
    Nonempty (PolygonalReplacementTubeChainData G D controlDisks) := by
-- BODY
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
  obtain ⟨residualPieceData⟩ :=
    PolygonalReplacementResidualPieceDataExists G D controlDisks
      boundaryPoints edgeBoundaryEndpoints edgeParam edgeParam_spec
      sourceBoundaryParam targetBoundaryParam sourceBoundaryParam_eq
      targetBoundaryParam_eq sourceBoundaryParam_lt_targetBoundaryParam
      intersectionCenterParam intersectionCenterParam_eq
      intersectionCenterParam_interior intersectionLeftParam
      intersectionRightParam intersection_cut_boundary
      intersection_cut_boundary_exhaustive residualPieceSkeleton
      residualPieceBasic residualPiece_basic_cert
      residualPiece_basic_avoids_vertex_disk_interiors
      residualPiece_basic_avoids_intersection_disk_interiors
      residualPiece_basic_remaining_arc_covered
  obtain ⟨tube, tube_open, originalPiece_subset_tube,
      tubes_pairwise_disjoint⟩ :=
    PolygonalReplacementResidualPieceTubeNeighborhoods G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData
  have straight_residual_piece_chain :=
    PolygonalReplacementStraightResidualPieceChainInTube G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData tube tube_open
      originalPiece_subset_tube
  have circular_residual_piece_chain :=
    PolygonalReplacementCircularResidualPieceChainInTube G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData tube tube_open
      originalPiece_subset_tube
  have source_endpoint_control_neighborhood :=
    PolygonalReplacementSourceEndpointControlDiskNeighborhood G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData tube tube_open
      originalPiece_subset_tube
  have circular_source_retained_point :=
    PolygonalReplacementCircularSourceRetainedPoint G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData
  have circular_source_retained_halfspace_point :=
    PolygonalReplacementCircularSourceRetainedHalfspacePoint G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData
  have circular_source_endpoint_chord_control :=
    PolygonalReplacementCircularSourceEndpointChordControl G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData tube tube_open
      originalPiece_subset_tube
  have circular_endpoint_supporting_halfspace :
      ∀ {c a b : EuclideanSpace ℝ (Fin 2)} {r : ℝ},
        0 ≤ r →
          a ∈ Metric.sphere c r →
            r ^ 2 ≤ inner ℝ (b - c) (a - c) →
              (∀ p : EuclideanSpace ℝ (Fin 2),
                p ∈ segment ℝ a b →
                  p ∈ Metric.closedBall c r →
                    p = a) ∧
                Disjoint (openSegment ℝ a b) (Metric.ball c r) :=
    @PolygonalReplacementCircularEndpointSupportingHalfspace
  have circular_endpoint_chord_pair :=
    PolygonalReplacementCircularEndpointChordPair G D controlDisks
      boundaryPoints edgeBoundaryEndpoints residualPieceData tube tube_open
      originalPiece_subset_tube
  have residual_originalPiece_closedBall_contact_only_endpoint :=
    PolygonalReplacementResidualOriginalPieceClosedBallContactOnlyEndpoint G D
      controlDisks boundaryPoints edgeBoundaryEndpoints residualPieceData
  have circular_middle_subarc_finite_safe_convex_cover :=
    PolygonalReplacementCircularMiddleSubarcFiniteSafeConvexCover G D
      controlDisks boundaryPoints edgeBoundaryEndpoints residualPieceData tube
      tube_open originalPiece_subset_tube
  have circular_middle_subarc_sampled_by_safe_cover :=
    PolygonalReplacementCircularMiddleSubarcSampledBySafeCover G D
      controlDisks boundaryPoints edgeBoundaryEndpoints residualPieceData tube
      tube_open originalPiece_subset_tube
  have circular_ordered_samples_basic_chord_controls :=
    @CircularOrderedSamplesBasicChordControls
  sorry
