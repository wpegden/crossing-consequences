import Tablet.BigonReroute
import Tablet.OrdinaryAdjacentEdgesSimultaneousBigonGeometryData
import Tablet.PolygonalArcPointCutData
import Tablet.StraightSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: OrdinaryAdjacentEdgesSimultaneousBigonReroute]
lemma OrdinaryAdjacentEdgesSimultaneousBigonReroute
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G)
    (u : V) (firstEdge secondEdge : G.edgeFinset)
    (firstArc secondArc : PolygonalArc)
    (x y : EuclideanSpace ℝ (Fin 2))
    (FirstCut : PolygonalArcPointCutData firstArc x)
    (SecondCut : PolygonalArcPointCutData secondArc x)
    (A B Bplus Rbeta H : Set (EuclideanSpace ℝ (Fin 2)))
    (Tail : BigonRerouteOrderedBetaTailData
      G D secondEdge u y B Bplus Rbeta H)
    (XA XB : Finset (EuclideanSpace ℝ (Fin 2)))
    (hx : x ∈ D.crossingSet)
    (Disk : OrdinaryLabeledCrossingDiskData G D ⟨x, hx⟩)
    (hedges : firstEdge ≠ secondEdge)
    (huFirst : u ∈ firstEdge.1)
    (hfirstCarrier : firstArc.carrier = (D.edgeArc firstEdge).carrier)
    (hfirstSource : firstArc.source = D.vertexPlacement u)
    (hsecondCarrier : secondArc.carrier = (D.edgeArc secondEdge).carrier)
    (hsecondSource : secondArc.source = D.vertexPlacement u)
    (hxFirst : x ∈ (D.edgeArc firstEdge).relativeInterior)
    (hxSecond : x ∈ (D.edgeArc secondEdge).relativeInterior)
    (hySecond : y ∈ (D.edgeArc secondEdge).relativeInterior)
    (hyx : y ≠ x)
    (hA : A = FirstCut.prefixArc.carrier)
    (hB : B = SecondCut.prefixArc.carrier)
    (hBplus : Bplus = segment ℝ x y)
    (hRbeta : Rbeta =
      (D.edgeArc secondEdge).carrier \ ((B ∪ Bplus) \ ({y} : Set _)))
    (hH : H =
      (⋃ edge : G.edgeFinset,
        if edge = firstEdge then
          (D.edgeArc edge).carrier \
            (A \ ({D.vertexPlacement u, x} : Set _))
        else if edge = secondEdge then
          (D.edgeArc edge).carrier \
            ((B \ ({D.vertexPlacement u, x} : Set _)) ∪
              (Bplus \ ({x, y} : Set _)))
        else (D.edgeArc edge).carrier) ∪
      {p | ∃ v : V, v ≠ u ∧ p = D.vertexPlacement v})
    (hATail : Disjoint A Tail.tailArc.carrier)
    (hAB : A ∩ B = ({D.vertexPlacement u, x} : Set _))
    (hBBplus : B ∩ Bplus = ({x} : Set _))
    (hBplusRel : Bplus \ ({x} : Set _) ⊆
      (D.edgeArc secondEdge).relativeInterior)
    (hBplusCross : ∀ p, p ∈ Bplus → p ∈ D.crossingSet → p = x)
    (hBplusNoVertex : ∀ v : V, D.vertexPlacement v ∈ Bplus → False)
    (hXASpec : ∀ p, p ∈ XA ↔
      p ∈ A \ ({D.vertexPlacement u, x} : Set _) ∧ p ∈ H)
    (hXBSpec : ∀ p, p ∈ XB ↔
      p ∈ B \ ({D.vertexPlacement u, x} : Set _) ∧ p ∈ H)
    (Geom : OrdinaryAdjacentEdgesSimultaneousBigonGeometryData
      G D u firstEdge secondEdge x y A B Bplus Rbeta H
      FirstCut.prefixArc XA hx Disk) :
    ∃ B' : PolygonalArc,
      ∃ D' : OrdinaryPolygonalDrawing G,
        D'.vertexPlacement = D.vertexPlacement ∧
          (∀ edge : G.edgeFinset, edge ≠ secondEdge →
            D'.edgeArc edge = D.edgeArc edge) ∧
          B'.carrier ⊆ (D'.edgeArc secondEdge).carrier ∧
          B'.source = D.vertexPlacement u ∧
          B'.target = y ∧
          B'.carrier ∩ A = ({D.vertexPlacement u} : Set _) ∧
          B'.carrier ∩ (B ∪ Bplus) =
            ({D.vertexPlacement u, y} : Set _) ∧
          B'.carrier ∩ Rbeta = ({y} : Set _) ∧
          (∀ v : V, v ≠ u → D.vertexPlacement v ∉ B'.carrier) ∧
          D'.crossingSet.card + XB.card + 1 ≤
            D.crossingSet.card + XA.card := by
-- BODY
  have arc_source_mem_carrier (Q : PolygonalArc) : Q.source ∈ Q.carrier := by
    rw [Q.carrier_eq]
    have hlen := Q.length_ge_two
    refine ⟨0, by omega, ?_⟩
    have hzero : Q.vertices[0] = Q.source := by
      have hh := Q.source_eq_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
      exact Option.some.inj hh
    rw [hzero]
    exact left_mem_segment ℝ Q.source Q.vertices[1]
  have arc_target_mem_carrier (Q : PolygonalArc) : Q.target ∈ Q.carrier := by
    rw [Q.carrier_eq]
    have hlen := Q.length_ge_two
    let m := Q.vertices.length - 2
    have hm : m + 1 < Q.vertices.length := by dsimp [m]; omega
    refine ⟨m, hm, ?_⟩
    have hlast : Q.vertices[m + 1] = Q.target := by
      have hh := Q.target_eq_last
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
      have hmLast : m + 1 = Q.vertices.length - 1 := by dsimp [m]; omega
      simpa [hmLast] using Option.some.inj hh
    rw [hlast]
    exact right_mem_segment ℝ Q.vertices[m] Q.target
  have hAsub : A ⊆ (D.edgeArc firstEdge).carrier := by
    rw [hA, ← hfirstCarrier]
    exact FirstCut.prefix_carrier_subset
  have hBsub : B ⊆ (D.edgeArc secondEdge).carrier := by
    rw [hB, ← hsecondCarrier]
    exact SecondCut.prefix_carrier_subset
  have hBplusSub : Bplus ⊆ (D.edgeArc secondEdge).carrier := by
    intro p hp
    by_cases hpx : p = x
    · subst p
      rw [(D.edgeArc secondEdge).relativeInterior_eq] at hxSecond
      exact hxSecond.1
    · have hpRel := hBplusRel ⟨hp, by simp [hpx]⟩
      rw [(D.edgeArc secondEdge).relativeInterior_eq] at hpRel
      exact hpRel.1
  have hAcarrier : FirstCut.prefixArc.carrier = A := hA.symm
  have hARbeta : Disjoint FirstCut.prefixArc.carrier Rbeta := by
    simpa only [hA, Tail.carrier_eq] using hATail
  have hAsource : FirstCut.prefixArc.source = D.vertexPlacement u :=
    FirstCut.prefix_source.trans hfirstSource
  have hAtarget : FirstCut.prefixArc.target = x := FirstCut.prefix_target
  have hStartExists :
      ∃ StartSector : Set (EuclideanSpace ℝ (Fin 2)),
        IsOpen StartSector ∧ Convex ℝ StartSector ∧
          StartSector ⊆ Geom.SelectedSide ∧
          D.vertexPlacement u ∈ closure StartSector ∧
          D.vertexPlacement u ∉ StartSector ∧
          StartSector ∩ ((A ∪ B ∪ Bplus ∪ Rbeta ∪ H) ∪ Geom.Bad) = ∅ ∧
          ∀ p, p ∈ XA →
            Disjoint (Metric.closedBall p (Geom.eventRadius p))
              (closure StartSector) := by
    exact ⟨Geom.StartSector, Geom.start_open, Geom.start_convex,
      Geom.start_subset_selected, Geom.source_mem_start_closure,
      Geom.source_not_mem_start, Geom.start_avoids_old,
      Geom.event_balls_avoid_start⟩
  have hBarcExists : ∃ Barc : PolygonalArc,
      Barc.carrier = B ∧ Barc.source = D.vertexPlacement u ∧ Barc.target = x := by
    exact ⟨SecondCut.prefixArc, hB.symm,
      SecondCut.prefix_source.trans hsecondSource, SecondCut.prefix_target⟩
  have hBplusArcExists : ∃ BplusArc : PolygonalArc,
      BplusArc.carrier = Bplus ∧ BplusArc.source = x ∧ BplusArc.target = y := by
    rcases StraightSegmentPolygonalArc x y hyx.symm with
      ⟨BplusArc, hsource, htarget, hcarrier, _hrelative⟩
    exact ⟨BplusArc, hcarrier.trans hBplus.symm, hsource, htarget⟩
  have huA : D.vertexPlacement u ∈ A := by
    rw [hA]
    simpa only [hAsource] using arc_source_mem_carrier FirstCut.prefixArc
  have hxA : x ∈ A := by
    rw [hA]
    simpa only [hAtarget] using arc_target_mem_carrier FirstCut.prefixArc
  have huB : D.vertexPlacement u ∈ B := by
    rw [hB]
    simpa only [SecondCut.prefix_source, hsecondSource] using
      arc_source_mem_carrier SecondCut.prefixArc
  have hxB : x ∈ B := by
    rw [hB]
    simpa only [SecondCut.prefix_target] using
      arc_target_mem_carrier SecondCut.prefixArc
  have hxBplus : x ∈ Bplus := by
    rw [hBplus]
    exact left_mem_segment ℝ x y
  have hyBplus : y ∈ Bplus := by
    rw [hBplus]
    exact right_mem_segment ℝ x y
  have hBadFinite : Set.Finite Geom.Bad := by
    rw [Geom.bad_eq_points]
    exact Geom.Kclean.points.finite_toSet
  have hKExists : ∃ K : FinitePolygonalSet, K.carrier = H :=
    ⟨Geom.Kclean, Geom.kclean_carrier⟩
  have hVerticesH : ∀ v : V, v ≠ u → D.vertexPlacement v ∈ H := by
    intro v hv
    rw [← Geom.kclean_carrier, Geom.Kclean.carrier_eq]
    exact Or.inl (Geom.non_u_vertices_are_points v hv)
  have hCleanExists :
      ∃ Aclean : PolygonalArc, ∃ Kclean : FinitePolygonalSet,
        Aclean = FirstCut.prefixArc ∧ Aclean.carrier = A ∧
        Aclean.source = D.vertexPlacement u ∧ Aclean.target = x ∧
        Kclean.carrier = H ∧
        (∀ v : V, v ≠ u → D.vertexPlacement v ∈ (Kclean.points : Set _)) ∧
        (Kclean.points : Set _) ⊆ Geom.Bad ∧
        (∀ p, p ∈ XA →
          p ∉ (Kclean.points : Set _) ∧
          ∃ j : ℕ, ∃ hj : j + 1 < Aclean.vertices.length,
            p ∈ openSegment ℝ Aclean.vertices[j] Aclean.vertices[j + 1] ∧
            ∃! s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
              s ∈ Kclean.segments ∧ p ∈ openSegment ℝ s.1 s.2 ∧
              ¬ ∃ c : ℝ, s.2 - s.1 =
                c • (Aclean.vertices[j + 1] - Aclean.vertices[j])) ∧
        (∀ p, p ∈ XA →
          0 < Geom.eventRadius p ∧
          Convex ℝ (Geom.SelectedSide ∩ Metric.ball p (Geom.eventRadius p)) ∧
          ∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            s ∈ Kclean.segments ∧ p ∈ openSegment ℝ s.1 s.2 ∧
            Metric.ball p (Geom.eventRadius p) ∩ H =
              Metric.ball p (Geom.eventRadius p) ∩ segment ℝ s.1 s.2 ∧
            Metric.ball p (Geom.eventRadius p) ∩ Rbeta = ∅) := by
    refine ⟨FirstCut.prefixArc, Geom.Kclean, rfl, hAcarrier, hAsource,
      hAtarget, Geom.kclean_carrier, Geom.non_u_vertices_are_points, ?_,
      Geom.event_clean_segments, Geom.event_local_geometry⟩
    rw [Geom.bad_eq_points]
  have hApproachExists :
      ∃ h : EuclideanSpace ℝ (Fin 2), ∃ Vin : Set (EuclideanSpace ℝ (Fin 2)),
      ∃ predecessor approach : PolygonalArc,
      ∃ lastGate : EuclideanSpace ℝ (Fin 2),
        predecessor.carrier ⊆ Geom.SelectedSide ∩ Vin ∧
        approach.carrier ⊆ Geom.SelectedSide ∩ Vin ∧
        predecessor.target = lastGate ∧ approach.source = lastGate ∧
        predecessor.carrier ∩ approach.carrier = ({lastGate} : Set _) ∧
        approach.target = h ∧
        approach.carrier ∩ segment ℝ h Geom.terminalGate = ({h} : Set _) ∧
        Disjoint predecessor.carrier (segment ℝ h Geom.terminalGate) ∧
        IsOpen Vin ∧ Convex ℝ Vin ∧ h ∈ Vin ∧ h ≠ Geom.terminalGate ∧
        h ∉ A ∪ B ∪ Bplus ∪ Rbeta ∪ H ∪ Geom.Bad ∧
        Vin ⊆ Geom.SelectedSide ∧ x ∈ closure Vin ∧
        (∃ eps : ℝ, 0 < eps ∧
          Geom.SelectedSide ∩ Metric.ball x eps ⊆ Vin) ∧
        Vin ⊆ Geom.DeltaX ∧ Vin ∩ Geom.Qx = ∅ ∧
        Vin ∩ ((A ∪ B ∪ Bplus ∪ Rbeta ∪ H) ∪ Geom.Bad) = ∅ ∧
        Geom.terminalGate ∈ closure Vin ∧ Geom.terminalGate ∉ Vin ∧
        segment ℝ h Geom.terminalGate ⊆ Vin ∪ ({Geom.terminalGate} : Set _) ∧
        openSegment ℝ h Geom.terminalGate ⊆ Vin ∧
        segment ℝ h Geom.terminalGate ∩
          (Geom.TerminalSideRegion ∪ ({Geom.terminalGate} : Set _)) =
            ({Geom.terminalGate} : Set _) ∧
        closure Vin ∩ closure Geom.TerminalSideRegion =
          ({Geom.terminalGate} : Set _) ∧
        closure Vin ∩ closure Geom.TerminalBridgeRegion = ∅ ∧
        Vin ∩ Geom.TerminalSideRegion = ∅ ∧
        ∀ p, p ∈ XA →
          Disjoint (Metric.closedBall p (Geom.eventRadius p)) (closure Vin) := by
    exact ⟨Geom.h, Geom.Vin, Geom.predecessor, Geom.approach, Geom.lastGate,
      Geom.predecessor_subset, Geom.approach_subset, Geom.predecessor_target,
      Geom.approach_source, Geom.predecessor_approach_meet,
      Geom.approach_target, Geom.approach_meets_terminal_segment,
      Geom.predecessor_disjoint_terminal_segment, Geom.vin_open,
      Geom.vin_convex, Geom.h_mem_vin, Geom.h_ne_terminal_gate,
      Geom.h_avoids_old, Geom.vin_subset_selected, Geom.x_mem_vin_closure,
      Geom.selected_near_x_subset_vin, Geom.vin_subset_deltaX,
      Geom.vin_q_disjoint, Geom.vin_avoids_old,
      Geom.terminal_gate_mem_vin_closure, Geom.terminal_gate_not_mem_vin,
      Geom.h_to_terminal_gate_segment, Geom.h_to_terminal_gate_open_segment,
      Geom.h_to_terminal_gate_meets_side, Geom.vin_side_closures,
      Geom.vin_bridge_closures_disjoint, Geom.vin_side_disjoint,
      Geom.event_balls_avoid_vin⟩
  exact BigonReroute G D firstEdge secondEdge u x y A B Bplus Rbeta H
    Geom.Bad Geom.DeltaX Geom.Qx Geom.TerminalSideRegion
    Geom.TerminalBridgeRegion Geom.terminalGate Geom.terminalSideSource
    Geom.quadrantGate Geom.eventRadius FirstCut.prefixArc Geom.S
    Geom.SelectedSide XA XB hedges huFirst Tail.u_mem_beta hx hxFirst hxSecond
    hySecond hyx hAsub hBsub hBplusSub hRbeta hH Tail hAcarrier hARbeta
    hAsource hAtarget Geom.selected_side_choice Geom.source_mem_selected_closure
    hStartExists hBarcExists hBplusArcExists huA hxA huB hxB hxBplus hyBplus
    hAB hBBplus hBplusRel hBplusCross hBplusNoVertex hBadFinite hKExists
    hVerticesH hXASpec hCleanExists Geom.event_closedBalls_pairwise
    Geom.selected_avoids_old Geom.selected_avoids_terminal_closures
    Geom.selected_meets_H_only_in_events Geom.x_mem_deltaX Geom.y_mem_deltaX
    Geom.bplus_subset_deltaX Geom.q_subset_deltaX Geom.q_convex
    Geom.q_compact_closure Geom.x_mem_q_closure Geom.q_has_nonterminal_point
    Geom.y_mem_q Geom.x_not_mem_q Geom.q_meets_old_only_at_y
    Geom.terminal_side_open Geom.terminal_side_convex
    Geom.terminal_side_compact_closure Geom.terminal_side_subset_deltaX
    Geom.terminal_side_avoids_old Geom.terminal_gate_mem_deltaX
    Geom.terminal_gate_mem_side_closure Geom.terminal_gate_not_mem_side
    Geom.terminal_gate_not_mem_q Geom.terminal_side_source_mem_side_closure
    Geom.terminal_side_source_mem_deltaX Geom.terminal_side_source_not_mem_side
    Geom.terminal_gate_ne_side_source Geom.terminal_side_segment
    Geom.terminal_side_open_segment Geom.terminal_bridge_open
    Geom.terminal_bridge_convex Geom.terminal_bridge_compact_closure
    Geom.terminal_bridge_subset_deltaX Geom.terminal_bridge_avoids_old
    Geom.terminal_side_source_mem_bridge_closure
    Geom.terminal_side_source_not_mem_bridge
    Geom.quadrant_gate_mem_bridge_closure Geom.quadrant_gate_not_mem_bridge
    Geom.terminal_side_source_ne_quadrant_gate Geom.terminal_bridge_segment
    Geom.terminal_bridge_open_segment Geom.quadrant_gate_mem_q
    Geom.quadrant_gate_ne_y Geom.bridge_segment_meets_q_at_gate
    Geom.side_bridge_closures Geom.side_q_closures_disjoint
    Geom.bridge_q_closures Geom.quadrant_to_y_segment
    Geom.quadrant_to_y_avoids_old hApproachExists hXBSpec
