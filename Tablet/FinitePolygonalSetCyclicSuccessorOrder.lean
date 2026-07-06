import Tablet.FinitePolygonalSetCyclicTraversalCuts
import Tablet.FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo
import Tablet.FinitePolygonalSetCyclicListedPointOnElementarySegment
import Tablet.FiniteElementarySegmentCutParameterList
import Tablet.FinitePolygonalSetCyclicElementarySegmentCutList
import Tablet.SimpleClosedPolygonalCurveEdgeArcTraversalList
import Tablet.FinitePolygonalSetCyclicElementarySegmentOccurrenceFamily
import Tablet.FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton
import Tablet.FinitePolygonalSetCyclicGlobalPieceStreamEnumeration
import Tablet.FinitePolygonalSetCyclicGlobalPieceStreamTransitionStep
import Tablet.FinitePolygonalSetCyclicUnnormalizedListedPointOccurrences
import Tablet.FinitePolygonalSetCyclicActualStreamAdjacencyBridge
import Tablet.FinitePolygonalSetCyclicActualStreamEndpointContinuityBridge
import Tablet.FinitePolygonalSetCyclicSourceOccurrenceCollapse
import Tablet.FinitePolygonalSetCyclicSameElementarySegmentSourceSeparation
import Tablet.FinitePolygonalSetCyclicPieceSourceNotSegmentTarget
import Tablet.FinitePolygonalSetCyclicGlobalSourceSeparation
import Tablet.FinitePolygonalSetCyclicActualNormalizedSourceCycle
import Tablet.FinitePolygonalSetCyclicNormalizedSourceSuccessorOrder
import Tablet.FinitePolygonalSetCyclicFilteredStreamIntervals
import Tablet.FinitePolygonalSetCyclicActualStreamIntervalBlocks
import Tablet.FinitePolygonalSetCyclicArcCarrierInteriorBasics
import Tablet.FinitePolygonalSetCyclicActualArcPieceOrderFacts
import Tablet.FinitePolygonalSetCyclicActualPieceCoverage
import Tablet.FinitePolygonalSetCyclicActualPieceStreamCases
import Tablet.FinitePolygonalSetCyclicActualPieceStreamBlockUnique

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicSuccessorOrder]
lemma FinitePolygonalSetCyclicSuccessorOrder
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier) :
    Nonempty (FinitePolygonalSetCyclicTraversalCuts J K) := by
-- BODY
  classical
  rcases FinitePolygonalSetCyclicActualPieceStreamCases J K hKJ with
    ⟨PieceIndex, pieceIndex_fintype, successor, pieceArc, pieceSegmentIndex,
      pieceSource, pieceTarget, pieceSourceParam, pieceTargetParam,
      pieceCarrier, arcPieceOrder, hparam_lt, hsource_eq, htarget_eq,
      hcarrier_eq, hno_listed_open, horder_nonempty, hhead_source,
      hlast_target, hconsecutive, htail_no_source,
      hsource_listed_eq_start, htarget_listed_eq_target, hsuccessor_cycle,
      hsuccessor_nondeg, hpieceCarrier_covers_curve,
      hpiece_mem_arcPieceOrder, pieceStream, hpieceStream_nodup,
      hpieceStream_mem, horder_mem_stream, horder_cases⟩
  letI : Fintype PieceIndex := pieceIndex_fintype
  rcases
    FinitePolygonalSetCyclicArcCarrierInteriorBasics
      J K successor pieceArc pieceSegmentIndex pieceSource pieceTarget
      pieceSourceParam pieceTargetParam hsource_eq htarget_eq pieceCarrier
      hcarrier_eq arcPieceOrder horder_nonempty hhead_source hlast_target
      (by intro p n hn; exact (hconsecutive p n hn).1)
      htail_no_source hsource_listed_eq_start htarget_listed_eq_target
      hpieceCarrier_covers_curve hpiece_mem_arcPieceOrder hno_listed_open with
    ⟨arcCarrier, arcInterior, harcCarrier_eq, hopen_subset, hjunction_mem,
      hstart_mem, htarget_mem, harc_in_curve, hcurve_covered,
      harcInterior_eq, hno_listed_in_interior⟩
  have hblock_unique :
      ∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        ∀ i : PieceIndex, i ∈ arcPieceOrder p → i ∈ arcPieceOrder q →
          p = q :=
    FinitePolygonalSetCyclicActualPieceStreamBlockUnique
      K successor pieceSource arcPieceOrder pieceStream hpieceStream_nodup
      hsource_listed_eq_start horder_cases
  have harcInteriors_disjoint :
      ∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        p ≠ q → Disjoint (arcInterior p) (arcInterior q) := by
    -- Residual fact: interiors of distinct retained-source blocks are disjoint.
    sorry
  exact ⟨{
    successor := successor
    arcCarrier := arcCarrier
    arcInterior := arcInterior
    pieceIndex := PieceIndex
    pieceIndex_fintype := pieceIndex_fintype
    pieceArc := pieceArc
    pieceSegmentIndex := pieceSegmentIndex
    pieceSource := pieceSource
    pieceTarget := pieceTarget
    pieceSourceParam := pieceSourceParam
    pieceTargetParam := pieceTargetParam
    pieceSourceParam_lt_targetParam := hparam_lt
    pieceSource_eq := hsource_eq
    pieceTarget_eq := htarget_eq
    pieceCarrier := pieceCarrier
    pieceCarrier_eq := hcarrier_eq
    arcPieceOrder := arcPieceOrder
    arcPieceOrder_nonempty := horder_nonempty
    arcPieceOrder_head_source := hhead_source
    arcPieceOrder_last_target := hlast_target
    arcPieceOrder_consecutive := hconsecutive
    arcCarrier_eq_pieceOrder := harcCarrier_eq
    ordered_piece_open_subset_arcInterior := hopen_subset
    ordered_consecutive_junction_mem_arcInterior := hjunction_mem
    successor_single_cycle := hsuccessor_cycle
    successor_nondegenerate := hsuccessor_nondeg
    arc_start_mem := hstart_mem
    arc_target_mem := htarget_mem
    arc_in_curve := harc_in_curve
    curve_covered_by_arcs := hcurve_covered
    arcInterior_eq := harcInterior_eq
    no_listed_point_in_arcInterior := hno_listed_in_interior
    arcInteriors_disjoint := harcInteriors_disjoint
  }⟩
