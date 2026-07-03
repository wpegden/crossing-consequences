import Tablet.PolygonalReplacementControlDiskData
import Tablet.PolygonalReplacementControlCenterDisks
import Tablet.GeometricArcCarrierEndpointOrInterior
import Tablet.GeometricArcCarrierCompact

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementControlDisks]
lemma PolygonalReplacementControlDisks {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    Nonempty (PolygonalReplacementControlDiskData G D) := by
-- BODY
  obtain ⟨centerVertexRadius, centerIntersectionRadius, hcenterVertex_pos,
      hcenterIntersection_pos, hcenter_vertex_vertex, hcenter_vertex_intersection,
      hcenter_intersection_intersection⟩ :=
    PolygonalReplacementControlCenterDisks G D
  have vertex_center_on_carrier_incident :
      ∀ ⦃v : V⦄ ⦃e : G.edgeFinset⦄,
        D.vertexPlacement v ∈ D.edgeCarrier e → v ∈ e.1 := by
    intro v e hp
    have hsource_mem :
        D.vertexPlacement v = D.edgeSource e → v ∈ e.1 := by
      intro hsrc
      rcases D.edgeArc_endpoints e with ⟨a, b, _hadj, heq, hend⟩
      rcases hend with hend | hend
      · have hva : v = a := by
          apply D.vertexPlacement_injective
          exact hsrc.trans hend.1
        have : a ∈ (Sym2.mk a b : Sym2 V) := by simp
        simpa [heq, hva] using this
      · have hvb : v = b := by
          apply D.vertexPlacement_injective
          exact hsrc.trans hend.1
        have : b ∈ (Sym2.mk a b : Sym2 V) := by simp
        simpa [heq, hvb] using this
    have htarget_mem :
        D.vertexPlacement v = D.edgeTarget e → v ∈ e.1 := by
      intro htgt
      rcases D.edgeArc_endpoints e with ⟨a, b, _hadj, heq, hend⟩
      rcases hend with hend | hend
      · have hvb : v = b := by
          apply D.vertexPlacement_injective
          exact htgt.trans hend.2
        have : b ∈ (Sym2.mk a b : Sym2 V) := by simp
        simpa [heq, hvb] using this
      · have hva : v = a := by
          apply D.vertexPlacement_injective
          exact htgt.trans hend.2
        have : a ∈ (Sym2.mk a b : Sym2 V) := by simp
        simpa [heq, hva] using this
    rcases GeometricArcCarrierEndpointOrInterior D e hp with hsrc | htgt | hint
    · exact hsource_mem hsrc
    · exact htarget_mem htgt
    · exact False.elim ((D.no_vertex_in_edge_interior v e) hint)
  have intersection_center_on_carrier_passing :
      ∀ ⦃x : {p // p ∈ D.intersectionPoints}⦄ ⦃e : G.edgeFinset⦄,
        x.1 ∈ D.edgeCarrier e → x.1 ∈ D.edgeRelativeInterior e := by
    intro x e hp
    have hx_spec := (D.intersectionPoints_spec x.1).mp x.2
    rcases hx_spec with ⟨e₁, _e₂, _hne, hx₁, _hx₂⟩
    have hnot_vertex : ∀ v : V, x.1 ≠ D.vertexPlacement v := by
      intro v hv
      have hmem : D.vertexPlacement v ∈ D.edgeRelativeInterior e₁ := by
        simpa [hv] using hx₁
      exact (D.no_vertex_in_edge_interior v e₁ hmem).elim
    have hsource_not : x.1 ≠ D.edgeSource e := by
      intro hsrc
      rcases D.edgeArc_endpoints e with ⟨a, b, _hadj, _heq, hend⟩
      rcases hend with hend | hend
      · exact hnot_vertex a (hsrc.trans hend.1)
      · exact hnot_vertex b (hsrc.trans hend.1)
    have htarget_not : x.1 ≠ D.edgeTarget e := by
      intro htgt
      rcases D.edgeArc_endpoints e with ⟨a, b, _hadj, _heq, hend⟩
      rcases hend with hend | hend
      · exact hnot_vertex b (htgt.trans hend.2)
      · exact hnot_vertex a (htgt.trans hend.2)
    rcases GeometricArcCarrierEndpointOrInterior D e hp with hsrc | htgt | hint
    · exact False.elim (hsource_not hsrc)
    · exact False.elim (htarget_not htgt)
    · exact hint
  let vertexAvoidInf : V → ℝ := fun v =>
    Finset.univ.inf'
      (show (Finset.univ : Finset (Option G.edgeFinset)).Nonempty from
        ⟨none, Finset.mem_univ none⟩)
      (fun oe : Option G.edgeFinset =>
        match oe with
        | none => (1 : ℝ)
        | some e =>
            if v ∈ e.1 then (1 : ℝ)
            else Metric.infDist (D.vertexPlacement v) (D.edgeCarrier e))
  have vertexAvoidInf_pos : ∀ v, 0 < vertexAvoidInf v := by
    intro v
    dsimp [vertexAvoidInf]
    exact (Finset.lt_inf'_iff _).2 (by
      intro oe _hoe
      cases oe with
      | none =>
          simp
      | some e =>
          by_cases hve : v ∈ e.1
          · simp [hve]
          · have hnot : D.vertexPlacement v ∉ D.edgeCarrier e := by
              intro hp
              exact hve (vertex_center_on_carrier_incident hp)
            have hcompact := GeometricArcCarrierCompact D e
            have hpos :
                0 < Metric.infDist (D.vertexPlacement v) (D.edgeCarrier e) :=
              (hcompact.1.isClosed.notMem_iff_infDist_pos hcompact.2).mp hnot
            simpa [hve] using hpos)
  let vertexAvoidRadius : V → ℝ := fun v => vertexAvoidInf v / 2
  have vertexAvoidRadius_pos : ∀ v, 0 < vertexAvoidRadius v := by
    intro v
    dsimp [vertexAvoidRadius]
    exact half_pos (vertexAvoidInf_pos v)
  have vertexAvoidRadius_lt :
      ∀ ⦃v : V⦄ ⦃e : G.edgeFinset⦄,
        v ∉ e.1 →
          vertexAvoidRadius v <
            Metric.infDist (D.vertexPlacement v) (D.edgeCarrier e) := by
    intro v e hve
    have hhalf : vertexAvoidRadius v < vertexAvoidInf v := by
      dsimp [vertexAvoidRadius]
      exact half_lt_self (vertexAvoidInf_pos v)
    have hle :
        vertexAvoidInf v ≤
          Metric.infDist (D.vertexPlacement v) (D.edgeCarrier e) := by
      let f : Option G.edgeFinset → ℝ := fun oe =>
        match oe with
        | none => (1 : ℝ)
        | some e =>
            if v ∈ e.1 then (1 : ℝ)
            else Metric.infDist (D.vertexPlacement v) (D.edgeCarrier e)
      have hentry : vertexAvoidInf v ≤ f (some e) := by
        dsimp [vertexAvoidInf, f]
        exact Finset.inf'_le f (Finset.mem_univ (some e))
      simpa [f, hve] using hentry
    exact hhalf.trans_le hle
  let intersectionAvoidInf : {p // p ∈ D.intersectionPoints} → ℝ := fun x =>
    Finset.univ.inf'
      (show (Finset.univ : Finset (Option G.edgeFinset)).Nonempty from
        ⟨none, Finset.mem_univ none⟩)
      (fun oe : Option G.edgeFinset =>
        match oe with
        | none => (1 : ℝ)
        | some e =>
            if x.1 ∈ D.edgeRelativeInterior e then (1 : ℝ)
            else Metric.infDist x.1 (D.edgeCarrier e))
  have intersectionAvoidInf_pos :
      ∀ x : {p // p ∈ D.intersectionPoints}, 0 < intersectionAvoidInf x := by
    intro x
    dsimp [intersectionAvoidInf]
    exact (Finset.lt_inf'_iff _).2 (by
      intro oe _hoe
      cases oe with
      | none =>
          simp
      | some e =>
          by_cases hxe : x.1 ∈ D.edgeRelativeInterior e
          · simp [hxe]
          · have hnot : x.1 ∉ D.edgeCarrier e := by
              intro hp
              exact hxe (intersection_center_on_carrier_passing hp)
            have hcompact := GeometricArcCarrierCompact D e
            have hpos : 0 < Metric.infDist x.1 (D.edgeCarrier e) :=
              (hcompact.1.isClosed.notMem_iff_infDist_pos hcompact.2).mp hnot
            simpa [hxe] using hpos)
  let intersectionAvoidRadius : {p // p ∈ D.intersectionPoints} → ℝ :=
    fun x => intersectionAvoidInf x / 2
  have intersectionAvoidRadius_pos :
      ∀ x : {p // p ∈ D.intersectionPoints}, 0 < intersectionAvoidRadius x := by
    intro x
    dsimp [intersectionAvoidRadius]
    exact half_pos (intersectionAvoidInf_pos x)
  have intersectionAvoidRadius_lt :
      ∀ ⦃x : {p // p ∈ D.intersectionPoints}⦄ ⦃e : G.edgeFinset⦄,
        x.1 ∉ D.edgeRelativeInterior e →
          intersectionAvoidRadius x < Metric.infDist x.1 (D.edgeCarrier e) := by
    intro x e hxe
    have hhalf : intersectionAvoidRadius x < intersectionAvoidInf x := by
      dsimp [intersectionAvoidRadius]
      exact half_lt_self (intersectionAvoidInf_pos x)
    have hle :
        intersectionAvoidInf x ≤ Metric.infDist x.1 (D.edgeCarrier e) := by
      let f : Option G.edgeFinset → ℝ := fun oe =>
        match oe with
        | none => (1 : ℝ)
        | some e =>
            if x.1 ∈ D.edgeRelativeInterior e then (1 : ℝ)
            else Metric.infDist x.1 (D.edgeCarrier e)
      have hentry : intersectionAvoidInf x ≤ f (some e) := by
        dsimp [intersectionAvoidInf, f]
        exact Finset.inf'_le f (Finset.mem_univ (some e))
      simpa [f, hxe] using hentry
    exact hhalf.trans_le hle
  let vertexRadius : V → ℝ := fun v => min (centerVertexRadius v) (vertexAvoidRadius v)
  let intersectionRadius : {p // p ∈ D.intersectionPoints} → ℝ :=
    fun x => min (centerIntersectionRadius x) (intersectionAvoidRadius x)
  have hvertex_pos : ∀ v, 0 < vertexRadius v := by
    intro v
    dsimp [vertexRadius]
    exact lt_min (hcenterVertex_pos v) (vertexAvoidRadius_pos v)
  have hintersection_pos : ∀ x, 0 < intersectionRadius x := by
    intro x
    dsimp [intersectionRadius]
    exact lt_min (hcenterIntersection_pos x) (intersectionAvoidRadius_pos x)
  have hvertex_le_center : ∀ v, vertexRadius v ≤ centerVertexRadius v := by
    intro v
    dsimp [vertexRadius]
    exact min_le_left _ _
  have hvertex_le_avoid : ∀ v, vertexRadius v ≤ vertexAvoidRadius v := by
    intro v
    dsimp [vertexRadius]
    exact min_le_right _ _
  have hintersection_le_center :
      ∀ x, intersectionRadius x ≤ centerIntersectionRadius x := by
    intro x
    dsimp [intersectionRadius]
    exact min_le_left _ _
  have hintersection_le_avoid :
      ∀ x, intersectionRadius x ≤ intersectionAvoidRadius x := by
    intro x
    dsimp [intersectionRadius]
    exact min_le_right _ _
  refine ⟨{
    vertexRadius := vertexRadius
    vertexRadius_pos := hvertex_pos
    intersectionRadius := intersectionRadius
    intersectionRadius_pos := hintersection_pos
    vertex_vertex_disjoint := ?_
    vertex_intersection_disjoint := ?_
    intersection_intersection_disjoint := ?_
    vertex_disk_meets_only_incident_edges := ?_
    vertex_boundary_unique := ?_
    vertex_boundary_point_edge_unique := ?_
    intersection_disk_meets_only_passing_edges := ?_
    intersection_boundary_two_points := ?_
    intersection_boundary_point_edge_unique := ?_ }⟩
  · intro v w hvw
    exact Disjoint.mono
      (Metric.closedBall_subset_closedBall (hvertex_le_center v))
      (Metric.closedBall_subset_closedBall (hvertex_le_center w))
      (hcenter_vertex_vertex hvw)
  · intro v x
    exact Disjoint.mono
      (Metric.closedBall_subset_closedBall (hvertex_le_center v))
      (Metric.closedBall_subset_closedBall (hintersection_le_center x))
      (hcenter_vertex_intersection v x)
  · intro x y hxy
    exact Disjoint.mono
      (Metric.closedBall_subset_closedBall (hintersection_le_center x))
      (Metric.closedBall_subset_closedBall (hintersection_le_center y))
      (hcenter_intersection_intersection hxy)
  · intro v e p hpball hpcarrier
    by_cases hve : v ∈ e.1
    · exact hve
    · exfalso
      have hpavoid :
          p ∈ Metric.closedBall (D.vertexPlacement v) (vertexAvoidRadius v) :=
        Metric.closedBall_subset_closedBall (hvertex_le_avoid v) hpball
      have hdis :
          Disjoint (Metric.closedBall (D.vertexPlacement v) (vertexAvoidRadius v))
            (D.edgeCarrier e) :=
        Metric.disjoint_closedBall_of_lt_infDist (vertexAvoidRadius_lt hve)
      exact (Set.disjoint_left.mp hdis) hpavoid hpcarrier
  · sorry
  · sorry
  · intro x e p hpball hpcarrier
    by_cases hxe : x.1 ∈ D.edgeRelativeInterior e
    · exact hxe
    · exfalso
      have hpavoid : p ∈ Metric.closedBall x.1 (intersectionAvoidRadius x) :=
        Metric.closedBall_subset_closedBall (hintersection_le_avoid x) hpball
      have hdis :
          Disjoint (Metric.closedBall x.1 (intersectionAvoidRadius x))
            (D.edgeCarrier e) :=
        Metric.disjoint_closedBall_of_lt_infDist (intersectionAvoidRadius_lt hxe)
      exact (Set.disjoint_left.mp hdis) hpavoid hpcarrier
  · sorry
  · sorry
