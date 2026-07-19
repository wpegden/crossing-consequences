import Tablet.JordanCurveSimultaneousCollarData
import Tablet.SimpleClosedCurveAsFinitePolygonalSet
import Tablet.PlanarClockwiseSweptTwoRayEndpointConesInSector
import Tablet.PolygonalArcCarrierCompact
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcEndpointLeftHalfTubeSubsetLeftCones
import Tablet.PolygonalArcInteriorTwoRaySectorChartTransport
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PositiveSeparation

open Classical
noncomputable section
set_option maxHeartbeats 4000000

-- [TABLET NODE: JordanCurveSimultaneousCollarDataExists]
lemma JordanCurveSimultaneousCollarDataExists
    (J : SimpleClosedPolygonalCurve) :
    Nonempty (JordanCurveSimultaneousCollarData J) := by
-- BODY
  classical
  let Edge := {gamma : PolygonalArc // gamma ∈ J.edgeArcs}
  have edge_nonempty : Nonempty Edge := by
    rcases J.edgeArcs_nonempty with ⟨gamma, hgamma⟩
    exact ⟨⟨gamma, hgamma⟩⟩
  letI : Nonempty Edge := edge_nonempty
  let presentation : FinitePolygonalSet :=
    Classical.choose (SimpleClosedCurveAsFinitePolygonalSet J)
  have presentation_carrier_eq : presentation.carrier = J.carrier :=
    Classical.choose_spec (SimpleClosedCurveAsFinitePolygonalSet J)
  have arc_ends_ne (Q : PolygonalArc) : Q.source ≠ Q.target := by
    intro h
    have hlen := Q.length_ge_two
    have hzero : Q.vertices[0] = Q.source := by
      have hh := Q.source_eq_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
      exact Option.some.inj hh
    have hlast : Q.vertices[Q.vertices.length - 1] = Q.target := by
      have ht := Q.target_eq_last
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ht
      exact Option.some.inj ht
    have hidx := (Q.simple_vertices.getElem_inj_iff
      (i := 0) (j := Q.vertices.length - 1)
      (hi := by omega) (hj := by omega)).1 (by rw [hzero, hlast, h])
    omega
  have arc_source_mem (Q : PolygonalArc) : Q.source ∈ Q.carrier := by
    have hlen := Q.length_ge_two
    rw [Q.carrier_eq]
    have hfirst : 0 + 1 < Q.vertices.length := by omega
    refine ⟨0, hfirst, ?_⟩
    have hzero : Q.vertices[0] = Q.source := by
      have hh := Q.source_eq_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
      exact Option.some.inj hh
    simpa [hzero] using left_mem_segment ℝ Q.source Q.vertices[1]
  have arc_target_mem (Q : PolygonalArc) : Q.target ∈ Q.carrier := by
    have hlen := Q.length_ge_two
    rw [Q.carrier_eq]
    let i := Q.vertices.length - 2
    have hi : i + 1 < Q.vertices.length := by
      dsimp [i]
      omega
    refine ⟨i, hi, ?_⟩
    have hlast : Q.vertices[Q.vertices.length - 1] = Q.target := by
      have ht := Q.target_eq_last
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ht
      exact Option.some.inj ht
    have hi_succ : i + 1 = Q.vertices.length - 1 := by
      dsimp [i]
      omega
    simpa [hi_succ, hlast] using right_mem_segment ℝ Q.vertices[i] Q.target
  have target_injective : Function.Injective (fun gamma : Edge => gamma.1.target) := by
    intro gamma delta htarget
    change gamma.1.target = delta.1.target at htarget
    by_contra hne
    by_cases hsucc : delta = J.successor gamma
    · have hsource_target : delta.1.source = delta.1.target := by
        calc
          delta.1.source = gamma.1.target := by
            rw [hsucc, J.adjacent_endpoint gamma]
          _ = delta.1.target := htarget
      exact arc_ends_ne delta.1 hsource_target
    · by_cases hpred : J.successor delta = gamma
      · have hsource_target : gamma.1.source = gamma.1.target := by
          calc
            gamma.1.source = delta.1.target := by
              rw [← hpred, ← J.adjacent_endpoint delta]
            _ = gamma.1.target := htarget.symm
        exact arc_ends_ne gamma.1 hsource_target
      · have hdisj := J.nonadjacent_disjoint gamma delta (Ne.symm hne) hsucc hpred
        exact (Set.disjoint_left.mp hdisj (arc_target_mem gamma.1))
          (by rw [htarget]; exact arc_target_mem delta.1)
  have target_not_nonincident (gamma delta : Edge)
      (hne : delta ≠ gamma) (hsucc : delta ≠ J.successor gamma) :
      gamma.1.target ∉ delta.1.carrier := by
    intro hmem
    by_cases hpred : J.successor delta = gamma
    · have hinter : gamma.1.target ∈
          delta.1.carrier ∩ (J.successor delta).1.carrier := by
        refine ⟨hmem, ?_⟩
        rw [hpred]
        exact arc_target_mem gamma.1
      rw [J.adjacent_intersection delta] at hinter
      have heq : gamma.1.target = delta.1.target := by simpa using hinter
      have hsource_target : gamma.1.source = gamma.1.target := by
        calc
          gamma.1.source = delta.1.target := by
            rw [← hpred, ← J.adjacent_endpoint delta]
          _ = gamma.1.target := heq.symm
      exact arc_ends_ne gamma.1 hsource_target
    · have hdisj := J.nonadjacent_disjoint gamma delta hne hsucc hpred
      exact (Set.disjoint_left.mp hdisj (arc_target_mem gamma.1)) hmem
  let isoSource : Edge → ℝ := fun gamma =>
    Classical.choose (PolygonalArcEndpointIsolationExists gamma.1)
  let isoTarget : Edge → ℝ := fun gamma =>
    Classical.choose
      (Classical.choose_spec (PolygonalArcEndpointIsolationExists gamma.1))
  have iso (gamma : Edge) :
      PolygonalArcEndpointIsolation gamma.1 (isoSource gamma) (isoTarget gamma) := by
    exact Classical.choose_spec
      (Classical.choose_spec (PolygonalArcEndpointIsolationExists gamma.1))
  have carrier_separation (gamma delta : Edge)
      (hne : delta ≠ gamma) (hsucc : delta ≠ J.successor gamma) :
      ∃ d : ℝ, 0 < d ∧ ∀ z ∈ delta.1.carrier, d ≤ dist gamma.1.target z := by
    have hdisj : Disjoint ({gamma.1.target} : Set _) delta.1.carrier := by
      rw [Set.disjoint_left]
      intro z hz hzd
      have hz_eq : z = gamma.1.target := by simpa using hz
      exact target_not_nonincident gamma delta hne hsucc (hz_eq ▸ hzd)
    obtain ⟨d, hd, hbound⟩ := PositiveSeparation
      (Set.singleton_nonempty gamma.1.target) ⟨delta.1.source, arc_source_mem delta.1⟩
      isCompact_singleton (PolygonalArcCarrierCompact delta.1) hdisj
    exact ⟨d, hd, fun z hz => hbound gamma.1.target (by simp) z hz⟩
  let carrierMargin : Edge × Edge → ℝ := fun gd =>
    if h : gd.2 = gd.1 ∨ gd.2 = J.successor gd.1 then 1
    else Classical.choose (carrier_separation gd.1 gd.2
      (not_or.mp h).1 (not_or.mp h).2)
  have carrierMargin_pos (gd : Edge × Edge) : 0 < carrierMargin gd := by
    dsimp [carrierMargin]
    split
    · norm_num
    · exact (Classical.choose_spec (carrier_separation gd.1 gd.2
        (not_or.mp ‹¬ (gd.2 = gd.1 ∨ gd.2 = J.successor gd.1)›).1
        (not_or.mp ‹¬ (gd.2 = gd.1 ∨ gd.2 = J.successor gd.1)›).2)).1
  have carrierMargin_le (gamma delta : Edge)
      (hne : delta ≠ gamma) (hsucc : delta ≠ J.successor gamma)
      (z) (hz : z ∈ delta.1.carrier) :
      carrierMargin (gamma, delta) ≤ dist gamma.1.target z := by
    dsimp [carrierMargin]
    simp only [hne, hsucc, or_false, ↓reduceDIte]
    exact (Classical.choose_spec
      (carrier_separation gamma delta hne hsucc)).2 z hz
  have finite_small (f : Edge × Edge → ℝ) (hf : ∀ a, 0 < f a) :
      ∃ r : ℝ, 0 < r ∧ ∀ a, r < f a := by
    let values : Finset ℝ := Finset.univ.image f
    have hvalues : values.Nonempty := by
      let a : Edge × Edge := Classical.choice inferInstance
      exact ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    let m : ℝ := values.min' hvalues
    have hm_pos : 0 < m := by
      have hm_mem := Finset.min'_mem values hvalues
      rcases Finset.mem_image.mp hm_mem with ⟨a, _ha, haeq⟩
      change 0 < values.min' hvalues
      rw [← haeq]
      exact hf a
    refine ⟨m / 2, by linarith, ?_⟩
    intro a
    have hm_le : m ≤ f a := Finset.min'_le values (f a)
      (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
    linarith
  let allBound : Edge × Edge → ℝ := fun gd =>
    min (isoSource gd.1) <|
      min (isoTarget gd.1) <|
        min (carrierMargin gd) <|
          if gd.1 = gd.2 then 1 else dist gd.1.1.target gd.2.1.target / 3
  have allBound_pos (gd : Edge × Edge) : 0 < allBound gd := by
    dsimp [allBound]
    have hs := (iso gd.1).source_pos
    have ht := (iso gd.1).target_pos
    have hc := carrierMargin_pos gd
    by_cases heq : gd.1 = gd.2
    · rw [if_pos heq]
      exact lt_min hs (lt_min ht (lt_min hc zero_lt_one))
    · have hd : 0 < dist gd.1.1.target gd.2.1.target :=
        dist_pos.mpr (target_injective.ne heq)
      rw [if_neg heq]
      exact lt_min hs (lt_min ht (lt_min hc (div_pos hd (by norm_num))))
  obtain ⟨vertexR, vertexR_pos, vertexR_lt⟩ :=
    finite_small (f := allBound) allBound_pos
  have vertexR_lt_source (gamma : Edge) : vertexR < isoSource gamma := by
    exact (lt_min_iff.mp (vertexR_lt (gamma, gamma))).1
  have vertexR_lt_target (gamma : Edge) : vertexR < isoTarget gamma := by
    have h := vertexR_lt (gamma, gamma)
    dsimp [allBound] at h
    exact (lt_min_iff.mp (lt_min_iff.mp h).2).1
  have vertexR_lt_margin (gamma delta : Edge) :
      vertexR < carrierMargin (gamma, delta) := by
    have h := vertexR_lt (gamma, delta)
    dsimp [allBound] at h
    exact (lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp h).2).2).1
  have vertexR_pair (gamma delta : Edge) (hne : gamma ≠ delta) :
      vertexR + vertexR < dist gamma.1.target delta.1.target := by
    have h := vertexR_lt (gamma, delta)
    dsimp [allBound] at h
    simp [hne] at h
    have hthird : vertexR < dist gamma.1.target delta.1.target / 3 :=
      h.2.2.2
    have hd : 0 < dist gamma.1.target delta.1.target :=
      dist_pos.mpr (target_injective.ne hne)
    linarith
  let vertexRadius : Edge → ℝ := fun _ => vertexR
  have endpointIsolation (gamma : Edge) :
      PolygonalArcEndpointIsolation gamma.1
        (vertexRadius (J.successor.symm gamma)) (vertexRadius gamma) := by
    have hIso := iso gamma
    have hsle : vertexR ≤ isoSource gamma := (vertexR_lt_source gamma).le
    have htle : vertexR ≤ isoTarget gamma := (vertexR_lt_target gamma).le
    refine
      { source_pos := by simpa [vertexRadius] using vertexR_pos
        target_pos := by simpa [vertexRadius] using vertexR_pos
        source_lt_initial_length := by
          simpa [vertexRadius] using (vertexR_lt_source gamma).trans
            hIso.source_lt_initial_length
        target_lt_terminal_length := by
          simpa [vertexRadius] using (vertexR_lt_target gamma).trans
            hIso.target_lt_terminal_length
        endpoint_closedBalls_disjoint := by
          exact hIso.endpoint_closedBalls_disjoint.mono
            (Metric.closedBall_subset_closedBall hsle)
            (Metric.closedBall_subset_closedBall htle)
        source_closedBall_carrier_subset_initial_segment := by
          dsimp
          intro z hz
          exact hIso.source_closedBall_carrier_subset_initial_segment
            ⟨Metric.closedBall_subset_closedBall hsle hz.1, hz.2⟩
        target_closedBall_carrier_subset_terminal_segment := by
          dsimp
          intro z hz
          exact hIso.target_closedBall_carrier_subset_terminal_segment
            ⟨Metric.closedBall_subset_closedBall htle hz.1, hz.2⟩ }
  have vertexClosedDisks_disjoint (gamma delta : Edge) (hne : gamma ≠ delta) :
      Disjoint (Metric.closedBall gamma.1.target (vertexRadius gamma))
        (Metric.closedBall delta.1.target (vertexRadius delta)) := by
    apply Metric.closedBall_disjoint_closedBall
    simpa [vertexRadius] using vertexR_pair gamma delta hne
  have vertexDisk_curve_eq (gamma : Edge) :
      Metric.ball gamma.1.target (vertexRadius gamma) ∩ J.carrier =
        Metric.ball gamma.1.target (vertexRadius gamma) ∩
          (gamma.1.carrier ∪ (J.successor gamma).1.carrier) := by
    ext z
    constructor
    · rintro ⟨hzball, hzJ⟩
      rw [J.carrier_eq] at hzJ
      rcases Set.mem_iUnion.mp hzJ with ⟨delta, hzdelta⟩
      refine ⟨hzball, ?_⟩
      by_cases heq : delta = gamma
      · exact Or.inl (heq ▸ hzdelta)
      · by_cases hsucc : delta = J.successor gamma
        · exact Or.inr (hsucc ▸ hzdelta)
        · exfalso
          have hm := carrierMargin_le gamma delta heq hsucc z hzdelta
          have hrm := vertexR_lt_margin gamma delta
          have hzdist : dist gamma.1.target z < vertexR := by
            simpa [vertexRadius, dist_comm] using hzball
          linarith
    · rintro ⟨hzball, hz⟩
      refine ⟨hzball, ?_⟩
      rw [J.carrier_eq]
      rcases hz with hz | hz
      · exact Set.mem_iUnion.mpr ⟨gamma, hz⟩
      · exact Set.mem_iUnion.mpr ⟨J.successor gamma, hz⟩
  let terminalDirection : Edge → EuclideanSpace ℝ (Fin 2) := fun gamma =>
    gamma.1.vertices[gamma.1.vertices.length - 2]'(by
      have hlen := gamma.1.length_ge_two
      omega) - gamma.1.target
  let initialDirection : Edge → EuclideanSpace ℝ (Fin 2) := fun gamma =>
    gamma.1.vertices[1]'(Nat.lt_of_succ_le gamma.1.length_ge_two) - gamma.1.source
  have terminalDirection_ne (gamma : Edge) : terminalDirection gamma ≠ 0 := by
    have hdist : 0 < PolygonalArcTerminalEndpointSegmentLength gamma.1 :=
      (endpointIsolation gamma).target_pos.trans
        (endpointIsolation gamma).target_lt_terminal_length
    rw [PolygonalArcTerminalEndpointSegmentLength] at hdist
    exact sub_ne_zero.mpr (dist_pos.mp hdist).symm
  have initialDirection_ne (gamma : Edge) : initialDirection gamma ≠ 0 := by
    have hdist : 0 < PolygonalArcInitialEndpointSegmentLength gamma.1 :=
      (endpointIsolation gamma).source_pos.trans
        (endpointIsolation gamma).source_lt_initial_length
    rw [PolygonalArcInitialEndpointSegmentLength] at hdist
    exact sub_ne_zero.mpr (dist_pos.mp hdist).symm
  have terminal_ball_carrier_eq (gamma : Edge) :
      Metric.ball gamma.1.target vertexR ∩ gamma.1.carrier =
        {q | q ∈ Metric.ball gamma.1.target vertexR ∧
          (q = gamma.1.target ∨ ∃ t : ℝ, 0 < t ∧
            q = gamma.1.target + t • terminalDirection gamma)} := by
    have hlen := gamma.1.length_ge_two
    ext q
    constructor
    · rintro ⟨hqball, hqcarrier⟩
      have hqclosed : q ∈ Metric.closedBall gamma.1.target vertexR :=
        Metric.ball_subset_closedBall hqball
      have hqsegment :=
        (endpointIsolation gamma).target_closedBall_carrier_subset_terminal_segment
          ⟨hqclosed, hqcarrier⟩
      rw [segment_eq_image_lineMap] at hqsegment
      rcases hqsegment with ⟨t, ht, hq⟩
      refine ⟨hqball, ?_⟩
      by_cases ht0 : t = 0
      · left
        simpa [ht0, AffineMap.lineMap_apply_module] using hq.symm
      · right
        refine ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), ?_⟩
        rw [← hq]
        apply PiLp.ext
        intro k
        fin_cases k <;>
          simp [terminalDirection, AffineMap.lineMap_apply_module] <;> ring
    · rintro ⟨hqball, hqeq | ⟨t, ht, hqeq⟩⟩
      · exact ⟨hqball, hqeq ▸ arc_target_mem gamma.1⟩
      · refine ⟨hqball, ?_⟩
        have hnorm :
            dist (gamma.1.target + t • terminalDirection gamma) gamma.1.target =
              t * ‖terminalDirection gamma‖ := by
          rw [dist_eq_norm]
          have hsub : gamma.1.target + t • terminalDirection gamma - gamma.1.target =
              t • terminalDirection gamma := by abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have hR_lt_norm : vertexR < ‖terminalDirection gamma‖ := by
          have h : vertexR < PolygonalArcTerminalEndpointSegmentLength gamma.1 := by
            simpa [vertexRadius] using
              (endpointIsolation gamma).target_lt_terminal_length
          rw [PolygonalArcTerminalEndpointSegmentLength, dist_eq_norm] at h
          have hneg : gamma.1.target -
              gamma.1.vertices[gamma.1.vertices.length - 2] =
                -(terminalDirection gamma) := by
            dsimp [terminalDirection]
            abel
          simpa [hneg] using h
        have ht_lt_one : t < 1 := by
          rw [hqeq, Metric.mem_ball, hnorm] at hqball
          have hnpos := norm_pos_iff.mpr (terminalDirection_ne gamma)
          nlinarith
        rw [gamma.1.carrier_eq]
        let j := gamma.1.vertices.length - 2
        have hj : j + 1 < gamma.1.vertices.length := by
          dsimp [j]
          omega
        have hjlast : gamma.1.vertices[j + 1] = gamma.1.target := by
          have htgt := gamma.1.target_eq_last
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at htgt
          have hidx : j + 1 = gamma.1.vertices.length - 1 := by
            dsimp [j]
            omega
          simpa [hidx] using Option.some.inj htgt
        refine ⟨j, hj, ?_⟩
        rw [segment_eq_image_lineMap]
        refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
        rw [hqeq]
        apply PiLp.ext
        intro k
        fin_cases k <;>
          simp [j, terminalDirection, hjlast, AffineMap.lineMap_apply_module] <;> ring
  have initial_ball_carrier_eq (gamma : Edge) :
      Metric.ball gamma.1.source vertexR ∩ gamma.1.carrier =
        {q | q ∈ Metric.ball gamma.1.source vertexR ∧
          (q = gamma.1.source ∨ ∃ t : ℝ, 0 < t ∧
            q = gamma.1.source + t • initialDirection gamma)} := by
    have hlen := gamma.1.length_ge_two
    ext q
    constructor
    · rintro ⟨hqball, hqcarrier⟩
      have hqclosed : q ∈ Metric.closedBall gamma.1.source vertexR :=
        Metric.ball_subset_closedBall hqball
      have hqsegment :=
        (endpointIsolation gamma).source_closedBall_carrier_subset_initial_segment
          ⟨hqclosed, hqcarrier⟩
      rw [segment_eq_image_lineMap] at hqsegment
      rcases hqsegment with ⟨t, ht, hq⟩
      refine ⟨hqball, ?_⟩
      by_cases ht0 : t = 0
      · left
        simpa [ht0, AffineMap.lineMap_apply_module] using hq.symm
      · right
        refine ⟨t, lt_of_le_of_ne ht.1 (Ne.symm ht0), ?_⟩
        rw [← hq]
        apply PiLp.ext
        intro k
        fin_cases k <;>
          simp [initialDirection, AffineMap.lineMap_apply_module] <;> ring
    · rintro ⟨hqball, hqeq | ⟨t, ht, hqeq⟩⟩
      · exact ⟨hqball, hqeq ▸ arc_source_mem gamma.1⟩
      · refine ⟨hqball, ?_⟩
        have hnorm :
            dist (gamma.1.source + t • initialDirection gamma) gamma.1.source =
              t * ‖initialDirection gamma‖ := by
          rw [dist_eq_norm]
          have hsub : gamma.1.source + t • initialDirection gamma - gamma.1.source =
              t • initialDirection gamma := by abel
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
        have hR_lt_norm : vertexR < ‖initialDirection gamma‖ := by
          have h : vertexR < PolygonalArcInitialEndpointSegmentLength gamma.1 := by
            simpa [vertexRadius] using
              (endpointIsolation gamma).source_lt_initial_length
          rw [PolygonalArcInitialEndpointSegmentLength, dist_eq_norm] at h
          have hneg : gamma.1.source - gamma.1.vertices[1] =
              -(initialDirection gamma) := by
            dsimp [initialDirection]
            abel
          calc
            vertexR < ‖gamma.1.source - gamma.1.vertices[1]‖ := h
            _ = ‖initialDirection gamma‖ := by rw [hneg, norm_neg]
        have ht_lt_one : t < 1 := by
          rw [hqeq, Metric.mem_ball, hnorm] at hqball
          have hnpos := norm_pos_iff.mpr (initialDirection_ne gamma)
          nlinarith
        rw [gamma.1.carrier_eq]
        have hfirst : 0 + 1 < gamma.1.vertices.length := by omega
        have hzero : gamma.1.vertices[0] = gamma.1.source := by
          have hsrc := gamma.1.source_eq_head
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hsrc
          exact Option.some.inj hsrc
        refine ⟨0, hfirst, ?_⟩
        rw [segment_eq_image_lineMap]
        refine ⟨t, ⟨ht.le, ht_lt_one.le⟩, ?_⟩
        rw [hqeq]
        apply PiLp.ext
        intro k
        fin_cases k <;>
          simp [initialDirection, hzero, AffineMap.lineMap_apply_module] <;> ring
  have adjacent_directions_not_same (gamma : Edge) :
      ¬ ∃ a : ℝ, 0 < a ∧
        initialDirection (J.successor gamma) = a • terminalDirection gamma := by
    rintro ⟨a, ha, hdir⟩
    let tau : ℝ := min (1 / 2 : ℝ) (1 / (2 * a))
    have htau_pos : 0 < tau := by
      dsimp [tau]
      exact lt_min (by norm_num) (one_div_pos.mpr (by positivity))
    have htau_lt_one : tau < 1 := by
      have hle : tau ≤ 1 / 2 := min_le_left _ _
      linarith
    have hataule : a * tau ≤ 1 / 2 := by
      have hle : tau ≤ 1 / (2 * a) := min_le_right _ _
      have := mul_le_mul_of_nonneg_left hle ha.le
      have hcalc : a * (1 / (2 * a)) = 1 / 2 := by
        field_simp [ne_of_gt ha]
      linarith
    have hatau_pos : 0 < a * tau := mul_pos ha htau_pos
    have hatau_lt_one : a * tau < 1 := by linarith
    let q : EuclideanSpace ℝ (Fin 2) :=
      gamma.1.target + tau • initialDirection (J.successor gamma)
    have q_mem_successor : q ∈ (J.successor gamma).1.carrier := by
      rw [(J.successor gamma).1.carrier_eq]
      have hfirst : 0 + 1 < (J.successor gamma).1.vertices.length := by
        have hlen := (J.successor gamma).1.length_ge_two
        omega
      refine ⟨0, hfirst, ?_⟩
      rw [segment_eq_image_lineMap]
      refine ⟨tau, ⟨htau_pos.le, htau_lt_one.le⟩, ?_⟩
      have hsource : (J.successor gamma).1.source = gamma.1.target :=
        (J.adjacent_endpoint gamma).symm
      have hzero : (J.successor gamma).1.vertices[0] =
          (J.successor gamma).1.source := by
        have hs := (J.successor gamma).1.source_eq_head
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hs
        exact Option.some.inj hs
      apply PiLp.ext
      intro k
      fin_cases k <;>
        simp [q, initialDirection, hsource, hzero,
          AffineMap.lineMap_apply_module] <;> ring
    have q_mem_gamma : q ∈ gamma.1.carrier := by
      rw [gamma.1.carrier_eq]
      let j := gamma.1.vertices.length - 2
      have hj : j + 1 < gamma.1.vertices.length := by
        have hlen := gamma.1.length_ge_two
        dsimp [j]
        omega
      refine ⟨j, hj, ?_⟩
      rw [segment_eq_image_lineMap]
      refine ⟨1 - a * tau, ⟨by linarith, by linarith⟩, ?_⟩
      have hjlast : gamma.1.vertices[j + 1] = gamma.1.target := by
        have ht := gamma.1.target_eq_last
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ht
        have hidx : j + 1 = gamma.1.vertices.length - 1 := by
          dsimp [j]
          omega
        simpa [hidx] using Option.some.inj ht
      apply PiLp.ext
      intro k
      have hdirk := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x k) hdir
      fin_cases k <;>
        simp [q, terminalDirection, initialDirection, hjlast,
          AffineMap.lineMap_apply_module] at hdirk ⊢ <;> nlinarith
    have q_eq_target : q = gamma.1.target := by
      have hqinter : q ∈ gamma.1.carrier ∩ (J.successor gamma).1.carrier :=
        ⟨q_mem_gamma, q_mem_successor⟩
      rw [J.adjacent_intersection gamma] at hqinter
      simpa using hqinter
    have hzero : tau • initialDirection (J.successor gamma) = 0 := by
      have : q - gamma.1.target = 0 := sub_eq_zero.mpr q_eq_target
      simpa [q] using this
    exact initialDirection_ne (J.successor gamma)
      ((smul_eq_zero.mp hzero).resolve_left (ne_of_gt htau_pos))
  have vertex_ball_curve_as_rays (gamma : Edge) :
      Metric.ball gamma.1.target vertexR ∩ J.carrier =
        {q | q ∈ Metric.ball gamma.1.target vertexR ∧
          ∃ t : ℝ, 0 < t ∧ q = gamma.1.target + t • terminalDirection gamma} ∪
        {q | q ∈ Metric.ball gamma.1.target vertexR ∧
          ∃ t : ℝ, 0 < t ∧
            q = gamma.1.target + t • initialDirection (J.successor gamma)} ∪
        ({gamma.1.target} : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hsuccSource : (J.successor gamma).1.source = gamma.1.target :=
      (J.adjacent_endpoint gamma).symm
    ext q
    constructor
    · intro hq
      change q ∈ Metric.ball gamma.1.target (vertexRadius gamma) ∩ J.carrier at hq
      have hq' : q ∈ Metric.ball gamma.1.target vertexR ∩
          (gamma.1.carrier ∪ (J.successor gamma).1.carrier) := by
        rw [← vertexDisk_curve_eq gamma]
        exact hq
      rcases hq' with ⟨hqball, hqgamma | hqsucc⟩
      · have ht := Set.ext_iff.mp (terminal_ball_carrier_eq gamma) q |>.mp
          ⟨hqball, hqgamma⟩
        rcases ht.2 with hqp | ht
        · exact Or.inr (by simpa [hqp])
        · exact Or.inl (Or.inl ⟨hqball, ht⟩)
      · have hs := Set.ext_iff.mp (initial_ball_carrier_eq (J.successor gamma)) q |>.mp
          ⟨by simpa [hsuccSource] using hqball, hqsucc⟩
        rcases hs.2 with hqp | hs
        · exact Or.inr (by simpa [hsuccSource] using hqp)
        · exact Or.inl (Or.inr ⟨hqball, by simpa [hsuccSource] using hs⟩)
    · intro hq
      have hqball : q ∈ Metric.ball gamma.1.target vertexR := by
        rcases hq with (hq | hq) | hq
        · exact hq.1
        · exact hq.1
        · have hqp : q = gamma.1.target := by simpa using hq
          simpa [hqp] using vertexR_pos
      refine ⟨hqball, ?_⟩
      rw [J.carrier_eq]
      rcases hq with (hq | hq) | hq
      · apply Set.mem_iUnion.mpr
        refine ⟨gamma, ?_⟩
        exact ((Set.ext_iff.mp (terminal_ball_carrier_eq gamma) q).mpr
          ⟨hq.1, Or.inr hq.2⟩).2
      · apply Set.mem_iUnion.mpr
        refine ⟨J.successor gamma, ?_⟩
        exact ((Set.ext_iff.mp (initial_ball_carrier_eq (J.successor gamma)) q).mpr
          ⟨by simpa [hsuccSource] using hq.1,
            Or.inr (by simpa [hsuccSource] using hq.2)⟩).2
      · have hqp : q = gamma.1.target := by simpa using hq
        exact Set.mem_iUnion.mpr ⟨gamma, hqp ▸ arc_target_mem gamma.1⟩
  have origin_mem_twoRay_left_closure (a c s : ℝ) (ha : 0 < a)
      (hpos : 0 < s ∨ s = 0 ∧ c < 0) :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure
        {z | z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a ∧
          0 < z 1 ∧ c * z 1 - s * z 0 < 0} := by
    let w : EuclideanSpace ℝ (Fin 2) :=
      if 0 < s then
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then c + 1 else s)
      else
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else 1)
    have hw1 : 0 < w 1 := by
      dsimp [w]
      split_ifs with hs
      · simpa using hs
      · norm_num
    have hwcross : c * w 1 - s * w 0 < 0 := by
      dsimp [w]
      split_ifs with hs
      · simp
        nlinarith
      · simp
        rcases hpos with hs' | ⟨hs0, hc⟩
        · exact (hs hs').elim
        · nlinarith
    rw [Metric.mem_closure_iff]
    intro eps heps
    let B : ℝ := ‖w‖ + 1
    have hB : 0 < B := by positivity
    let d : ℝ := min (a / (2 * B)) (eps / (2 * B))
    have hd : 0 < d := by
      dsimp [d]
      positivity
    have hdB_a : d * B ≤ a / 2 := by
      have hle : d ≤ a / (2 * B) := min_le_left _ _
      calc
        d * B ≤ (a / (2 * B)) * B :=
          mul_le_mul_of_nonneg_right hle hB.le
        _ = a / 2 := by field_simp [hB.ne']
    have hdB_eps : d * B ≤ eps / 2 := by
      have hle : d ≤ eps / (2 * B) := min_le_right _ _
      calc
        d * B ≤ (eps / (2 * B)) * B :=
          mul_le_mul_of_nonneg_right hle hB.le
        _ = eps / 2 := by field_simp [hB.ne']
    let y := d • w
    refine ⟨y, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hd]
        have hwle : ‖w‖ ≤ B := by dsimp [B]; linarith [norm_nonneg w]
        have := mul_le_mul_of_nonneg_left hwle hd.le
        nlinarith
      · change 0 < d * w 1
        exact mul_pos hd hw1
      · change c * (d * w 1) - s * (d * w 0) < 0
        nlinarith [mul_pos hd (neg_pos.mpr hwcross)]
    · rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      have hwle : ‖w‖ ≤ B := by dsimp [B]; linarith [norm_nonneg w]
      have := mul_le_mul_of_nonneg_left hwle hd.le
      nlinarith
  have origin_mem_twoRay_right_closure (a c s : ℝ) (ha : 0 < a) :
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure
        {z | z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) a ∧
          (z 1 < 0 ∨ 0 < c * z 1 - s * z 0)} := by
    let w : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else -1)
    rw [Metric.mem_closure_iff]
    intro eps heps
    let B : ℝ := ‖w‖ + 1
    have hB : 0 < B := by positivity
    let d : ℝ := min (a / (2 * B)) (eps / (2 * B))
    have hd : 0 < d := by
      dsimp [d]
      positivity
    have hdB_a : d * B ≤ a / 2 := by
      have hle : d ≤ a / (2 * B) := min_le_left _ _
      calc
        d * B ≤ (a / (2 * B)) * B :=
          mul_le_mul_of_nonneg_right hle hB.le
        _ = a / 2 := by field_simp [hB.ne']
    have hdB_eps : d * B ≤ eps / 2 := by
      have hle : d ≤ eps / (2 * B) := min_le_right _ _
      calc
        d * B ≤ (eps / (2 * B)) * B :=
          mul_le_mul_of_nonneg_right hle hB.le
        _ = eps / 2 := by field_simp [hB.ne']
    let y := d • w
    refine ⟨y, ?_, ?_⟩
    · refine ⟨?_, Or.inl ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos hd]
        have hwle : ‖w‖ ≤ B := by dsimp [B]; linarith [norm_nonneg w]
        have := mul_le_mul_of_nonneg_left hwle hd.le
        nlinarith
      · change d * w 1 < 0
        simp [w, hd]
    · rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hd]
      have hwle : ‖w‖ ≤ B := by dsimp [B]; linarith [norm_nonneg w]
      have := mul_le_mul_of_nonneg_left hwle hd.le
      nlinarith
  have chart_origin_mem_closure (p d : EuclideanSpace ℝ (Fin 2))
      {S : Set (EuclideanSpace ℝ (Fin 2))}
      (hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure S) :
      p ∈ closure ((fun z : EuclideanSpace ℝ (Fin 2) =>
        p + z 0 • d + z 1 • PlanarRot90 d) '' S) := by
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) =>
        p + z 0 • d + z 1 • PlanarRot90 d) := by fun_prop
    apply image_closure_subset_closure_image hcont
    exact ⟨0, hzero, by simp⟩
  have planarChart_injective (p d : EuclideanSpace ℝ (Fin 2)) (hd : d ≠ 0) :
      Function.Injective (fun z : EuclideanSpace ℝ (Fin 2) =>
        p + z 0 • d + z 1 • PlanarRot90 d) := by
    intro z w hzw
    have hrep : (0 : EuclideanSpace ℝ (Fin 2)) =
        (z 0 - w 0) • d + (z 1 - w 1) • PlanarRot90 d := by
      have hzero :
          (p + z 0 • d + z 1 • PlanarRot90 d) -
              (p + w 0 • d + w 1 • PlanarRot90 d) = 0 :=
        sub_eq_zero.mpr hzw
      apply PiLp.ext
      intro k
      have hk := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x k) hzero
      fin_cases k <;> simp at hk ⊢ <;> linarith
    have hcoeff := PlanarRot90CoefficientUniqueness (d := d)
      (v := (0 : EuclideanSpace ℝ (Fin 2))) hd hrep
    apply PiLp.ext
    intro k
    fin_cases k
    · have hzero : z 0 - w 0 = 0 := by simpa using hcoeff.1
      exact sub_eq_zero.mp hzero
    · have hzero : z 1 - w 1 = 0 := by simpa using hcoeff.2
      exact sub_eq_zero.mp hzero
  have planarChart_radial_subset_ball
      (p d : EuclideanSpace ℝ (Fin 2)) (R : ℝ) (hd : d ≠ 0) (hR : 0 < R) :
      (fun z : EuclideanSpace ℝ (Fin 2) =>
          p + z 0 • d + z 1 • PlanarRot90 d) ''
          {z | z 0 ^ 2 + z 1 ^ 2 < (R / ‖d‖) ^ 2} ⊆
        Metric.ball p R := by
    rintro q ⟨z, hz, rfl⟩
    have horth : inner ℝ (z 0 • d) (z 1 • PlanarRot90 d) = 0 := by
      rw [inner_smul_left, inner_smul_right, PlanarRot90Orthogonal]
      ring
    have hnormsq : ‖z 0 • d + z 1 • PlanarRot90 d‖ ^ 2 =
        (z 0 ^ 2 + z 1 ^ 2) * ‖d‖ ^ 2 := by
      have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
      calc
        ‖z 0 • d + z 1 • PlanarRot90 d‖ ^ 2 =
            ‖z 0 • d + z 1 • PlanarRot90 d‖ *
              ‖z 0 • d + z 1 • PlanarRot90 d‖ := by rw [pow_two]
        _ = ‖z 0 • d‖ * ‖z 0 • d‖ +
            ‖z 1 • PlanarRot90 d‖ * ‖z 1 • PlanarRot90 d‖ := hpyth
        _ = (z 0 ^ 2 + z 1 ^ 2) * ‖d‖ ^ 2 := by
          rw [norm_smul, norm_smul, PlanarRot90Norm]
          rw [Real.norm_eq_abs, Real.norm_eq_abs]
          nlinarith [sq_abs (z 0), sq_abs (z 1)]
    have hdnorm : 0 < ‖d‖ := norm_pos_iff.mpr hd
    have hmul := mul_lt_mul_of_pos_right hz (sq_pos_of_pos hdnorm)
    have hscale : (R / ‖d‖) ^ 2 * ‖d‖ ^ 2 = R ^ 2 := by
      field_simp [ne_of_gt hdnorm]
    have hsq : ‖z 0 • d + z 1 • PlanarRot90 d‖ ^ 2 < R ^ 2 := by
      rw [hnormsq]
      simpa [hscale] using hmul
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : (p + z 0 • d + z 1 • PlanarRot90 d) - p =
        z 0 • d + z 1 • PlanarRot90 d := by abel
    rw [hsub]
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp hsq
  have vertex_sector_exists (gamma : Edge) :
      ∃ L R : Set (EuclideanSpace ℝ (Fin 2)), ∃ K : ℝ,
        0 < K ∧ L.Nonempty ∧ R.Nonempty ∧ IsOpen L ∧ IsOpen R ∧
          IsConnected L ∧ IsConnected R ∧
          L ⊆ Metric.ball gamma.1.target vertexR ∧
          R ⊆ Metric.ball gamma.1.target vertexR ∧
          L ⊆ J.carrierᶜ ∧ R ⊆ J.carrierᶜ ∧ Disjoint L R ∧
          Metric.ball gamma.1.target vertexR \ J.carrier = L ∪ R ∧
          gamma.1.target ∈ closure L ∧ gamma.1.target ∈ closure R ∧
          PolygonalArcTerminalEndpointLeftCone gamma.1 vertexR K ⊆ L ∧
          PolygonalArcInitialEndpointLeftCone (J.successor gamma).1 vertexR K ⊆ L ∧
          PolygonalArcInitialEndpointLeftCone (PolygonalArcReverse gamma.1)
              vertexR K ⊆ R ∧
          PolygonalArcTerminalEndpointLeftCone
              (PolygonalArcReverse (J.successor gamma).1) vertexR K ⊆ R := by
    let p := gamma.1.target
    let u := terminalDirection gamma
    let v := initialDirection (J.successor gamma)
    rcases PolygonalArcInteriorTwoRaySectorChartTransport p u v vertexR
        vertexR_pos (terminalDirection_ne gamma)
        (initialDirection_ne (J.successor gamma))
        (adjacent_directions_not_same gamma) with
      ⟨base, other, c, s, hbase, hrep, hpos, hsector⟩
    rcases hbase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · let a : ℝ := vertexR / ‖u‖
      let chart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun z => p + z 0 • u + z 1 • PlanarRot90 u
      let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 a
      let Gbase : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ z 1 = 0 ∧ 0 < z 0}
      let Gother : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ ∃ t : ℝ, 0 < t ∧ z 0 = t * c ∧ z 1 = t * s}
      let Lmodel : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ 0 < z 1 ∧ c * z 1 - s * z 0 < 0}
      let Rmodel : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ (z 1 < 0 ∨ 0 < c * z 1 - s * z 0)}
      change
        0 < a ∧ IsOpen (chart '' C) ∧ IsOpen (chart '' Lmodel) ∧
          IsOpen (chart '' Rmodel) ∧ IsConnected (chart '' Lmodel) ∧
          IsConnected (chart '' Rmodel) ∧
          Disjoint (chart '' Lmodel) (chart '' Rmodel) ∧
          chart '' C = Metric.ball p vertexR ∧
          chart '' Gbase =
            {q | q ∈ Metric.ball p vertexR ∧
              ∃ t : ℝ, 0 < t ∧ q = p + t • u} ∧
          chart '' Gother =
            {q | q ∈ Metric.ball p vertexR ∧
              ∃ t : ℝ, 0 < t ∧ q = p + t • v} ∧
          Disjoint (chart '' Lmodel)
            ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) ∧
          Disjoint (chart '' Rmodel)
            ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) ∧
          Metric.ball p vertexR \
              ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) =
            chart '' Lmodel ∪ chart '' Rmodel at hsector
      rcases hsector with
        ⟨ha, _hCopen, hLopen, hRopen, hLconn, hRconn, hdisj,
          hCeq, hGbase, hGother, _hLbad, _hRbad, hsplit⟩
      have hbad :
          (chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _) =
            Metric.ball p vertexR ∩ J.carrier := by
        calc
          (chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _) =
              {q | q ∈ Metric.ball p vertexR ∧
                ∃ t : ℝ, 0 < t ∧ q = p + t • u} ∪
              {q | q ∈ Metric.ball p vertexR ∧
                ∃ t : ℝ, 0 < t ∧ q = p + t • v} ∪ ({p} : Set _) := by
                rw [hGbase, hGother]
          _ = Metric.ball p vertexR ∩ J.carrier := by
            simpa [p, u, v] using (vertex_ball_curve_as_rays gamma).symm
      have hpartition : Metric.ball p vertexR \ J.carrier =
          (chart '' Rmodel) ∪ (chart '' Lmodel) := by
        calc
          Metric.ball p vertexR \ J.carrier =
              Metric.ball p vertexR \ (Metric.ball p vertexR ∩ J.carrier) := by
                ext q
                simp only [Set.mem_diff, Set.mem_inter_iff]
                tauto
          _ = Metric.ball p vertexR \
              ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) := by
                rw [hbad]
          _ = (chart '' Rmodel) ∪ (chart '' Lmodel) := by
                rw [hsplit, Set.union_comm]
      have hLclosure : p ∈ closure (chart '' Lmodel) := by
        apply chart_origin_mem_closure p u
        change (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure
          {z | z ∈ Metric.ball 0 a ∧ 0 < z 1 ∧ c * z 1 - s * z 0 < 0}
        exact origin_mem_twoRay_left_closure a c s ha hpos
      have hRclosure : p ∈ closure (chart '' Rmodel) := by
        apply chart_origin_mem_closure p u
        change (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure
          {z | z ∈ Metric.ball 0 a ∧ (z 1 < 0 ∨ 0 < c * z 1 - s * z 0)}
        exact origin_mem_twoRay_right_closure a c s ha
      have hnot : -s ≠ 0 ∨ c < 0 := by
        rcases hpos with hs | ⟨hs, hc⟩
        · exact Or.inl (neg_ne_zero.mpr (ne_of_gt hs))
        · exact Or.inr hc
      have hswept := PlanarClockwiseSweptTwoRayEndpointConesInSector
        p u v vertexR c (-s) vertexR_pos (terminalDirection_ne gamma)
        (initialDirection_ne (J.successor gamma)) hnot (by simpa using hrep)
      dsimp only at hswept
      rcases hswept.2.2 with ⟨_coneR, coneK, _hconeR, hconeK, _⟩
      let directK : ℝ := if 0 < s then s / (2 * (|c| + 1)) else 1
      have directK_pos : 0 < directK := by
        dsimp [directK]
        split_ifs with hs
        · positivity
        · norm_num
      let K := min coneK directK
      have hK : 0 < K := lt_min hconeK directK_pos
      have hdirect_bound (hs : 0 < s) : |c| * directK < s := by
        have hden : 0 < 2 * (|c| + 1) := by positivity
        have hnum_lt : |c| < 2 * (|c| + 1) := by
          nlinarith [abs_nonneg c]
        calc
          |c| * directK = s * (|c| / (2 * (|c| + 1))) := by
            rw [show directK = s / (2 * (|c| + 1)) by simp [directK, hs]]
            ring
          _ < s * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).2 hnum_lt) hs
          _ = s := by ring
      have base_upper_cross_neg (z : EuclideanSpace ℝ (Fin 2))
          (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hzK : z 1 < K * z 0) :
          c * z 1 - s * z 0 < 0 := by
        rcases hpos with hs | ⟨hs0, hc⟩
        · have hKle : K ≤ directK := min_le_right _ _
          have hzK' : z 1 < directK * z 0 :=
            lt_of_lt_of_le hzK (mul_le_mul_of_nonneg_right hKle hz0.le)
          have hcabs : c * z 1 ≤ |c| * z 1 :=
            mul_le_mul_of_nonneg_right (le_abs_self c) hz1.le
          have habsK : |c| * z 1 ≤ |c| * (directK * z 0) :=
            mul_le_mul_of_nonneg_left hzK'.le (abs_nonneg c)
          have hbound := hdirect_bound hs
          have hboundz : |c| * (directK * z 0) < s * z 0 := by
            calc
              |c| * (directK * z 0) = (|c| * directK) * z 0 := by ring
              _ < s * z 0 := mul_lt_mul_of_pos_right hbound hz0
          linarith
        · rw [hs0]
          simpa using mul_neg_of_neg_of_pos hc hz1
      have other_lower_first_pos (z : EuclideanSpace ℝ (Fin 2))
          (hz0 : 0 < z 0) (hz1 : z 1 < 0) (hzK : -K * z 0 < z 1) :
          0 < z 0 * s + z 1 * c := by
        rcases hpos with hs | ⟨hs0, hc⟩
        · have hKle : K ≤ directK := min_le_right _ _
          have hlow : -directK * z 0 < z 1 := by
            have hle : -directK * z 0 ≤ -K * z 0 := by
              nlinarith
            exact lt_of_le_of_lt hle hzK
          have habslow : |c| * (-directK * z 0) ≤ |c| * z 1 :=
            mul_le_mul_of_nonneg_left hlow.le (abs_nonneg c)
          have habsc : |c| * z 1 ≤ c * z 1 :=
            mul_le_mul_of_nonpos_right (le_abs_self c) hz1.le
          have hbound := hdirect_bound hs
          have hboundz : |c| * directK * z 0 < s * z 0 :=
            mul_lt_mul_of_pos_right hbound hz0
          nlinarith
        · rw [hs0]
          simpa [mul_comm] using mul_pos_of_neg_of_neg hz1 hc
      refine ⟨chart '' Rmodel, chart '' Lmodel, K, hK,
        (Set.Nonempty.of_closure ⟨p, hRclosure⟩),
        (Set.Nonempty.of_closure ⟨p, hLclosure⟩),
        hRopen, hLopen, hRconn, hLconn, ?_, ?_, ?_, ?_, hdisj.symm,
        hpartition, hRclosure, hLclosure, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inl hq
        exact hmem.1
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inr hq
        exact hmem.1
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inl hq
        exact hmem.2
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inr hq
        exact hmem.2
      · rw [PolygonalArcTerminalEndpointLeftCone]
        rintro q ⟨z, hz, rfl⟩
        have hlen := gamma.1.length_ge_two
        refine ⟨z, ?_, rfl⟩
        refine ⟨?_, Or.inl hz.2.2.2⟩
        change z ∈ C
        have hdist : dist gamma.1.target
            gamma.1.vertices[gamma.1.vertices.length - 2] = ‖u‖ := by
          rw [dist_eq_norm]
          have hneg : gamma.1.target -
              gamma.1.vertices[gamma.1.vertices.length - 2] = -u := by
            dsimp [u, terminalDirection]
            abel
          rw [hneg, norm_neg]
        change z ∈ Metric.ball 0 a
        rw [EuclideanSpace.ball_zero_eq (n := Fin 2) a ha.le]
        simpa [Fin.sum_univ_two, a, hdist] using hz.2.1
      · rw [PolygonalArcInitialEndpointLeftCone]
        rintro q ⟨z, hz, rfl⟩
        have hlen := (J.successor gamma).1.length_ge_two
        have hsource : (J.successor gamma).1.source = p := by
          simpa [p] using (J.adjacent_endpoint gamma).symm
        have hdir : (J.successor gamma).1.vertices[1] -
            (J.successor gamma).1.source = v := by rfl
        have hdir' : (J.successor gamma).1.vertices[1] - p = v := by
          rw [← hsource]
          exact hdir
        rw [hsource]
        have hdist : dist (J.successor gamma).1.source
            (J.successor gamma).1.vertices[1] = ‖v‖ := by
          rw [dist_eq_norm]
          have hneg : (J.successor gamma).1.source -
              (J.successor gamma).1.vertices[1] = -v := by
            dsimp [v, initialDirection]
            abel
          rw [hneg, norm_neg]
        have hqball :
            p + z 0 • v + z 1 • PlanarRot90 v ∈ Metric.ball p vertexR := by
          apply planarChart_radial_subset_ball p v vertexR
            (initialDirection_ne (J.successor gamma)) vertexR_pos
          have hrad := hz.2.1
          have hrad' : z 0 ^ 2 + z 1 ^ 2 < (vertexR / ‖v‖) ^ 2 :=
            (congrArg (fun r : ℝ => z 0 ^ 2 + z 1 ^ 2 < r)
              (congrArg (fun x : ℝ => (vertexR / x) ^ 2) hdist)).mp hrad
          exact ⟨z, hrad', rfl⟩
        have hqC : p + z 0 • v + z 1 • PlanarRot90 v ∈ chart '' C := by
          rw [hCeq]
          exact hqball
        rcases hqC with ⟨w, hwC, hwq⟩
        let w' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then z 0 * c - z 1 * s else z 0 * s + z 1 * c)
        have hrot : PlanarRot90 v = (-s) • u + c • PlanarRot90 u := by
          rw [hrep]
          exact PlanarRot90LinearCombination u c s
        have hwq' : chart w' = p + z 0 • v + z 1 • PlanarRot90 v := by
          dsimp [chart, w']
          rw [hrot, hrep]
          apply PiLp.ext
          intro k
          fin_cases k <;> simp [PlanarRot90] <;> ring
        have hww : w = w' := planarChart_injective p u
          (terminalDirection_ne gamma) (hwq.trans hwq'.symm)
        refine ⟨w, ⟨hwC, Or.inr ?_⟩, ?_⟩
        · have hD : 0 < c ^ 2 + s ^ 2 := by
            rcases hpos with hs | ⟨hs0, hc⟩
            · nlinarith [sq_nonneg c]
            · nlinarith
          rw [hww]
          dsimp [w']
          simp
          nlinarith [mul_pos hz.2.2.1 hD]
        · simpa [v, initialDirection, hsource] using hwq
      · intro q hq
        rw [PolygonalArcInitialEndpointLeftCone] at hq
        rcases hq with ⟨z, hz, hqeq⟩
        have hlen := gamma.1.length_ge_two
        have hidx : gamma.1.vertices.length - 1 - 1 =
            gamma.1.vertices.length - 2 := by
          omega
        refine ⟨z, ?_, ?_⟩
        · refine ⟨?_, hz.2.2.1, base_upper_cross_neg z hz.1 hz.2.2.1 hz.2.2.2⟩
          have hdist : dist gamma.1.target
              gamma.1.vertices[gamma.1.vertices.length - 2] = ‖u‖ := by
            rw [dist_eq_norm]
            have hneg : gamma.1.target -
                gamma.1.vertices[gamma.1.vertices.length - 2] = -u := by
              dsimp [u, terminalDirection]
              abel
            rw [hneg, norm_neg]
          change z ∈ Metric.ball 0 a
          rw [EuclideanSpace.ball_zero_eq (n := Fin 2) a ha.le]
          simpa [Fin.sum_univ_two, a, PolygonalArcReverse,
            List.length_reverse, hidx, hdist] using hz.2.1
        · simpa [chart, p, u, terminalDirection, PolygonalArcReverse,
            List.length_reverse, hidx] using hqeq
      · intro q hq
        rw [PolygonalArcTerminalEndpointLeftCone] at hq
        rcases hq with ⟨z, hz, hqeq⟩
        let sigma := J.successor gamma
        have hsigma_source : sigma.1.source = p := by
          simpa [sigma, p] using (J.adjacent_endpoint gamma).symm
        have hsigma_len := sigma.1.length_ge_two
        have hidx : sigma.1.vertices.length - 1 -
            (sigma.1.vertices.length - 2) = 1 := by
          omega
        have hqeq' : q = p + z 0 • v + z 1 • PlanarRot90 v := by
          simpa [sigma, p, v, initialDirection, PolygonalArcReverse,
            List.length_reverse, hidx, hsigma_source] using hqeq.symm
        have hdist : dist sigma.1.source sigma.1.vertices[1] = ‖v‖ := by
          rw [dist_eq_norm]
          have hneg : sigma.1.source - sigma.1.vertices[1] = -v := by
            dsimp [sigma, v, initialDirection]
            abel
          rw [hneg, norm_neg]
        have hqball : p + z 0 • v + z 1 • PlanarRot90 v ∈ Metric.ball p vertexR := by
          apply planarChart_radial_subset_ball p v vertexR
            (initialDirection_ne sigma) vertexR_pos
          have hrad' : z 0 ^ 2 + z 1 ^ 2 < (vertexR / ‖v‖) ^ 2 :=
            (congrArg (fun r : ℝ => z 0 ^ 2 + z 1 ^ 2 < r)
              (congrArg (fun x : ℝ => (vertexR / x) ^ 2) hdist)).mp
              (by simpa [sigma, PolygonalArcReverse, List.length_reverse, hidx] using hz.2.1)
          exact ⟨z, hrad', rfl⟩
        have hqC : p + z 0 • v + z 1 • PlanarRot90 v ∈ chart '' C := by
          rw [hCeq]
          exact hqball
        rcases hqC with ⟨w, hwC, hwq⟩
        let w' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then z 0 * c - z 1 * s else z 0 * s + z 1 * c)
        have hrot : PlanarRot90 v = (-s) • u + c • PlanarRot90 u := by
          rw [hrep]
          exact PlanarRot90LinearCombination u c s
        have hwq' : chart w' = p + z 0 • v + z 1 • PlanarRot90 v := by
          dsimp [chart, w']
          rw [hrot, hrep]
          apply PiLp.ext
          intro k
          fin_cases k <;> simp [PlanarRot90] <;> ring
        have hww : w = w' := planarChart_injective p u
          (terminalDirection_ne gamma) (hwq.trans hwq'.symm)
        refine ⟨w, ⟨hwC, ?_, ?_⟩, ?_⟩
        · rw [hww]
          dsimp [w']
          exact other_lower_first_pos z hz.1 hz.2.2.2 hz.2.2.1
        · have hD : 0 < c ^ 2 + s ^ 2 := by
            rcases hpos with hs | ⟨hs0, hc⟩
            · nlinarith [sq_nonneg c]
            · nlinarith
          rw [hww]
          dsimp [w']
          simp
          have hprod : (c ^ 2 + s ^ 2) * z 1 < 0 :=
            mul_neg_of_pos_of_neg hD hz.2.2.2
          nlinarith
        · exact hwq.trans hqeq'.symm
    · let a : ℝ := vertexR / ‖v‖
      let chart : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun z => p + z 0 • v + z 1 • PlanarRot90 v
      let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 a
      let Gbase : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ z 1 = 0 ∧ 0 < z 0}
      let Gother : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ ∃ t : ℝ, 0 < t ∧ z 0 = t * c ∧ z 1 = t * s}
      let Lmodel : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ 0 < z 1 ∧ c * z 1 - s * z 0 < 0}
      let Rmodel : Set (EuclideanSpace ℝ (Fin 2)) :=
        {z | z ∈ C ∧ (z 1 < 0 ∨ 0 < c * z 1 - s * z 0)}
      change
        0 < a ∧ IsOpen (chart '' C) ∧ IsOpen (chart '' Lmodel) ∧
          IsOpen (chart '' Rmodel) ∧ IsConnected (chart '' Lmodel) ∧
          IsConnected (chart '' Rmodel) ∧
          Disjoint (chart '' Lmodel) (chart '' Rmodel) ∧
          chart '' C = Metric.ball p vertexR ∧
          chart '' Gbase =
            {q | q ∈ Metric.ball p vertexR ∧
              ∃ t : ℝ, 0 < t ∧ q = p + t • v} ∧
          chart '' Gother =
            {q | q ∈ Metric.ball p vertexR ∧
              ∃ t : ℝ, 0 < t ∧ q = p + t • u} ∧
          Disjoint (chart '' Lmodel)
            ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) ∧
          Disjoint (chart '' Rmodel)
            ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) ∧
          Metric.ball p vertexR \
              ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) =
            chart '' Lmodel ∪ chart '' Rmodel at hsector
      rcases hsector with
        ⟨ha, _hCopen, hLopen, hRopen, hLconn, hRconn, hdisj,
          hCeq, hGbase, hGother, _hLbad, _hRbad, hsplit⟩
      have hbad :
          (chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _) =
            Metric.ball p vertexR ∩ J.carrier := by
        calc
          (chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _) =
              {q | q ∈ Metric.ball p vertexR ∧
                ∃ t : ℝ, 0 < t ∧ q = p + t • v} ∪
              {q | q ∈ Metric.ball p vertexR ∧
                ∃ t : ℝ, 0 < t ∧ q = p + t • u} ∪ ({p} : Set _) := by
                rw [hGbase, hGother]
          _ = {q | q ∈ Metric.ball p vertexR ∧
                ∃ t : ℝ, 0 < t ∧ q = p + t • u} ∪
              {q | q ∈ Metric.ball p vertexR ∧
                ∃ t : ℝ, 0 < t ∧ q = p + t • v} ∪ ({p} : Set _) := by
                ac_rfl
          _ = Metric.ball p vertexR ∩ J.carrier := by
            simpa [p, u, v] using (vertex_ball_curve_as_rays gamma).symm
      have hpartition : Metric.ball p vertexR \ J.carrier =
          (chart '' Lmodel) ∪ (chart '' Rmodel) := by
        calc
          Metric.ball p vertexR \ J.carrier =
              Metric.ball p vertexR \ (Metric.ball p vertexR ∩ J.carrier) := by
                ext q
                simp only [Set.mem_diff, Set.mem_inter_iff]
                tauto
          _ = Metric.ball p vertexR \
              ((chart '' Gbase) ∪ (chart '' Gother) ∪ ({p} : Set _)) := by
                rw [hbad]
          _ = (chart '' Lmodel) ∪ (chart '' Rmodel) := hsplit
      have hLclosure : p ∈ closure (chart '' Lmodel) := by
        apply chart_origin_mem_closure p v
        change (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure
          {z | z ∈ Metric.ball 0 a ∧ 0 < z 1 ∧ c * z 1 - s * z 0 < 0}
        exact origin_mem_twoRay_left_closure a c s ha hpos
      have hRclosure : p ∈ closure (chart '' Rmodel) := by
        apply chart_origin_mem_closure p v
        change (0 : EuclideanSpace ℝ (Fin 2)) ∈ closure
          {z | z ∈ Metric.ball 0 a ∧ (z 1 < 0 ∨ 0 < c * z 1 - s * z 0)}
        exact origin_mem_twoRay_right_closure a c s ha
      have hnot : -s ≠ 0 ∨ c < 0 := by
        rcases hpos with hs | ⟨hs, hc⟩
        · exact Or.inl (neg_ne_zero.mpr (ne_of_gt hs))
        · exact Or.inr hc
      have hswept := PlanarClockwiseSweptTwoRayEndpointConesInSector
        p v u vertexR c (-s) vertexR_pos
        (initialDirection_ne (J.successor gamma)) (terminalDirection_ne gamma)
        hnot (by simpa using hrep)
      dsimp only at hswept
      rcases hswept.2.2 with ⟨_coneR, coneK, _hconeR, hconeK, _⟩
      let directK : ℝ := if 0 < s then s / (2 * (|c| + 1)) else 1
      have directK_pos : 0 < directK := by
        dsimp [directK]
        split_ifs with hs
        · positivity
        · norm_num
      let K := min coneK directK
      have hK : 0 < K := lt_min hconeK directK_pos
      have hdirect_bound (hs : 0 < s) : |c| * directK < s := by
        have hden : 0 < 2 * (|c| + 1) := by positivity
        have hnum_lt : |c| < 2 * (|c| + 1) := by
          nlinarith [abs_nonneg c]
        calc
          |c| * directK = s * (|c| / (2 * (|c| + 1))) := by
            rw [show directK = s / (2 * (|c| + 1)) by simp [directK, hs]]
            ring
          _ < s * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).2 hnum_lt) hs
          _ = s := by ring
      have base_upper_cross_neg (z : EuclideanSpace ℝ (Fin 2))
          (hz0 : 0 < z 0) (hz1 : 0 < z 1) (hzK : z 1 < K * z 0) :
          c * z 1 - s * z 0 < 0 := by
        rcases hpos with hs | ⟨hs0, hc⟩
        · have hKle : K ≤ directK := min_le_right _ _
          have hzK' : z 1 < directK * z 0 :=
            lt_of_lt_of_le hzK (mul_le_mul_of_nonneg_right hKle hz0.le)
          have hcabs : c * z 1 ≤ |c| * z 1 :=
            mul_le_mul_of_nonneg_right (le_abs_self c) hz1.le
          have habsK : |c| * z 1 ≤ |c| * (directK * z 0) :=
            mul_le_mul_of_nonneg_left hzK'.le (abs_nonneg c)
          have hbound := hdirect_bound hs
          have hboundz : |c| * (directK * z 0) < s * z 0 := by
            calc
              |c| * (directK * z 0) = (|c| * directK) * z 0 := by ring
              _ < s * z 0 := mul_lt_mul_of_pos_right hbound hz0
          linarith
        · rw [hs0]
          simpa using mul_neg_of_neg_of_pos hc hz1
      have other_lower_first_pos (z : EuclideanSpace ℝ (Fin 2))
          (hz0 : 0 < z 0) (hz1 : z 1 < 0) (hzK : -K * z 0 < z 1) :
          0 < z 0 * s + z 1 * c := by
        rcases hpos with hs | ⟨hs0, hc⟩
        · have hKle : K ≤ directK := min_le_right _ _
          have hlow : -directK * z 0 < z 1 := by
            have hle : -directK * z 0 ≤ -K * z 0 := by
              nlinarith
            exact lt_of_le_of_lt hle hzK
          have habslow : |c| * (-directK * z 0) ≤ |c| * z 1 :=
            mul_le_mul_of_nonneg_left hlow.le (abs_nonneg c)
          have habsc : |c| * z 1 ≤ c * z 1 :=
            mul_le_mul_of_nonpos_right (le_abs_self c) hz1.le
          have hbound := hdirect_bound hs
          have hboundz : |c| * directK * z 0 < s * z 0 :=
            mul_lt_mul_of_pos_right hbound hz0
          nlinarith
        · rw [hs0]
          simpa [mul_comm] using mul_pos_of_neg_of_neg hz1 hc
      refine ⟨chart '' Lmodel, chart '' Rmodel, K, hK,
        (Set.Nonempty.of_closure ⟨p, hLclosure⟩),
        (Set.Nonempty.of_closure ⟨p, hRclosure⟩),
        hLopen, hRopen, hLconn, hRconn, ?_, ?_, ?_, ?_, hdisj,
        hpartition, hLclosure, hRclosure, ?_, ?_, ?_, ?_⟩
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inl hq
        exact hmem.1
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inr hq
        exact hmem.1
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inl hq
        exact hmem.2
      · intro q hq
        have hmem : q ∈ Metric.ball p vertexR \ J.carrier := by
          rw [hpartition]
          exact Or.inr hq
        exact hmem.2
      · rw [PolygonalArcTerminalEndpointLeftCone]
        rintro q ⟨z, hz, rfl⟩
        have hlen := gamma.1.length_ge_two
        have hdist : dist gamma.1.target
            gamma.1.vertices[gamma.1.vertices.length - 2] = ‖u‖ := by
          rw [dist_eq_norm]
          have hneg : gamma.1.target -
              gamma.1.vertices[gamma.1.vertices.length - 2] = -u := by
            dsimp [u, terminalDirection]
            abel
          rw [hneg, norm_neg]
        have hqball : p + z 0 • u + z 1 • PlanarRot90 u ∈
            Metric.ball p vertexR := by
          apply planarChart_radial_subset_ball p u vertexR
            (terminalDirection_ne gamma) vertexR_pos
          have hrad' : z 0 ^ 2 + z 1 ^ 2 < (vertexR / ‖u‖) ^ 2 :=
            (congrArg (fun r : ℝ => z 0 ^ 2 + z 1 ^ 2 < r)
              (congrArg (fun x : ℝ => (vertexR / x) ^ 2) hdist)).mp hz.2.1
          exact ⟨z, hrad', rfl⟩
        have hqC : p + z 0 • u + z 1 • PlanarRot90 u ∈ chart '' C := by
          rw [hCeq]
          exact hqball
        rcases hqC with ⟨w, hwC, hwq⟩
        let w' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then z 0 * c - z 1 * s else z 0 * s + z 1 * c)
        have hrot : PlanarRot90 u = (-s) • v + c • PlanarRot90 v := by
          rw [hrep]
          exact PlanarRot90LinearCombination v c s
        have hwq' : chart w' = p + z 0 • u + z 1 • PlanarRot90 u := by
          dsimp [chart, w']
          rw [hrot, hrep]
          apply PiLp.ext
          intro k
          fin_cases k <;> simp [PlanarRot90] <;> ring
        have hww : w = w' := planarChart_injective p v
          (initialDirection_ne (J.successor gamma)) (hwq.trans hwq'.symm)
        refine ⟨w, ⟨hwC, ?_, ?_⟩, ?_⟩
        · rw [hww]
          dsimp [w']
          exact other_lower_first_pos z hz.1 hz.2.2.2 hz.2.2.1
        · have hD : 0 < c ^ 2 + s ^ 2 := by
            rcases hpos with hs | ⟨hs0, hc⟩
            · nlinarith [sq_nonneg c]
            · nlinarith
          rw [hww]
          dsimp [w']
          simp
          have hprod : (c ^ 2 + s ^ 2) * z 1 < 0 :=
            mul_neg_of_pos_of_neg hD hz.2.2.2
          nlinarith
        · simpa [p, u, terminalDirection] using hwq
      · rw [PolygonalArcInitialEndpointLeftCone]
        rintro q ⟨z, hz, rfl⟩
        let sigma := J.successor gamma
        have hsigma_len := sigma.1.length_ge_two
        have hsource : sigma.1.source = p := by
          simpa [sigma, p] using (J.adjacent_endpoint gamma).symm
        have hdist : dist sigma.1.source sigma.1.vertices[1] = ‖v‖ := by
          rw [dist_eq_norm]
          have hneg : sigma.1.source - sigma.1.vertices[1] = -v := by
            dsimp [sigma, v, initialDirection]
            abel
          rw [hneg, norm_neg]
        refine ⟨z, ?_, ?_⟩
        · refine ⟨?_, hz.2.2.1, base_upper_cross_neg z hz.1 hz.2.2.1 hz.2.2.2⟩
          change z ∈ Metric.ball 0 a
          rw [EuclideanSpace.ball_zero_eq (n := Fin 2) a ha.le]
          have hrad' : z 0 ^ 2 + z 1 ^ 2 < (vertexR / ‖v‖) ^ 2 :=
            (congrArg (fun r : ℝ => z 0 ^ 2 + z 1 ^ 2 < r)
              (congrArg (fun x : ℝ => (vertexR / x) ^ 2) hdist)).mp hz.2.1
          simpa [Fin.sum_univ_two, a] using hrad'
        · simpa [chart, sigma, p, v, initialDirection, hsource]
      · intro q hq
        rw [PolygonalArcInitialEndpointLeftCone] at hq
        rcases hq with ⟨z, hz, hqeq⟩
        have hlen := gamma.1.length_ge_two
        have hidx : gamma.1.vertices.length - 1 - 1 =
            gamma.1.vertices.length - 2 := by omega
        have hqeq' : q = p + z 0 • u + z 1 • PlanarRot90 u := by
          simpa [p, u, terminalDirection, PolygonalArcReverse,
            List.length_reverse, hidx] using hqeq.symm
        have hdist : dist gamma.1.target
            gamma.1.vertices[gamma.1.vertices.length - 2] = ‖u‖ := by
          rw [dist_eq_norm]
          have hneg : gamma.1.target -
              gamma.1.vertices[gamma.1.vertices.length - 2] = -u := by
            dsimp [u, terminalDirection]
            abel
          rw [hneg, norm_neg]
        have hqball : p + z 0 • u + z 1 • PlanarRot90 u ∈
            Metric.ball p vertexR := by
          apply planarChart_radial_subset_ball p u vertexR
            (terminalDirection_ne gamma) vertexR_pos
          have hradorig : z 0 ^ 2 + z 1 ^ 2 <
              (vertexR / dist gamma.1.target
                gamma.1.vertices[gamma.1.vertices.length - 2]) ^ 2 := by
            simpa [PolygonalArcReverse, List.length_reverse, hidx] using hz.2.1
          have hrad' : z 0 ^ 2 + z 1 ^ 2 < (vertexR / ‖u‖) ^ 2 :=
            (congrArg (fun r : ℝ => z 0 ^ 2 + z 1 ^ 2 < r)
              (congrArg (fun x : ℝ => (vertexR / x) ^ 2) hdist)).mp hradorig
          exact ⟨z, hrad', rfl⟩
        have hqC : p + z 0 • u + z 1 • PlanarRot90 u ∈ chart '' C := by
          rw [hCeq]
          exact hqball
        rcases hqC with ⟨w, hwC, hwq⟩
        let w' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then z 0 * c - z 1 * s else z 0 * s + z 1 * c)
        have hrot : PlanarRot90 u = (-s) • v + c • PlanarRot90 v := by
          rw [hrep]
          exact PlanarRot90LinearCombination v c s
        have hwq' : chart w' = p + z 0 • u + z 1 • PlanarRot90 u := by
          dsimp [chart, w']
          rw [hrot, hrep]
          apply PiLp.ext
          intro k
          fin_cases k <;> simp [PlanarRot90] <;> ring
        have hww : w = w' := planarChart_injective p v
          (initialDirection_ne (J.successor gamma)) (hwq.trans hwq'.symm)
        refine ⟨w, ⟨hwC, Or.inr ?_⟩, ?_⟩
        · have hD : 0 < c ^ 2 + s ^ 2 := by
            rcases hpos with hs | ⟨hs0, hc⟩
            · nlinarith [sq_nonneg c]
            · nlinarith
          rw [hww]
          dsimp [w']
          simp
          nlinarith [mul_pos hz.2.2.1 hD]
        · exact hwq.trans hqeq'.symm
      · intro q hq
        rw [PolygonalArcTerminalEndpointLeftCone] at hq
        rcases hq with ⟨z, hz, hqeq⟩
        let sigma := J.successor gamma
        have hsigma_len := sigma.1.length_ge_two
        have hsource : sigma.1.source = p := by
          simpa [sigma, p] using (J.adjacent_endpoint gamma).symm
        have hidx : sigma.1.vertices.length - 1 -
            (sigma.1.vertices.length - 2) = 1 := by omega
        have hdist : dist sigma.1.source sigma.1.vertices[1] = ‖v‖ := by
          rw [dist_eq_norm]
          have hneg : sigma.1.source - sigma.1.vertices[1] = -v := by
            dsimp [sigma, v, initialDirection]
            abel
          rw [hneg, norm_neg]
        refine ⟨z, ?_, ?_⟩
        · refine ⟨?_, Or.inl hz.2.2.2⟩
          have hradorig : z 0 ^ 2 + z 1 ^ 2 <
              (vertexR / dist sigma.1.source sigma.1.vertices[1]) ^ 2 := by
            simpa [sigma, PolygonalArcReverse, List.length_reverse, hidx] using hz.2.1
          have hrad' : z 0 ^ 2 + z 1 ^ 2 < (vertexR / ‖v‖) ^ 2 :=
            (congrArg (fun r : ℝ => z 0 ^ 2 + z 1 ^ 2 < r)
              (congrArg (fun x : ℝ => (vertexR / x) ^ 2) hdist)).mp hradorig
          change z ∈ Metric.ball 0 a
          rw [EuclideanSpace.ball_zero_eq (n := Fin 2) a ha.le]
          simpa [Fin.sum_univ_two, a] using hrad'
        · simpa [chart, sigma, p, v, initialDirection, PolygonalArcReverse,
            List.length_reverse, hidx, hsource] using hqeq
  choose leftVertexSector rightVertexSector vertexAperture
    hAperturePos hLne hRne hLopen hRopen hLconn hRconn hLdisk hRdisk
    hLcomp hRcomp hdisj hpartition hLclosure hRclosure hterminalLeft
    hsuccessorLeft hterminalRight hsuccessorRight using vertex_sector_exists
  let targetAperture : Edge → ℝ := vertexAperture
  let sourceAperture : Edge → ℝ := fun gamma =>
    vertexAperture (J.successor.symm gamma)
  refine ⟨{
    presentation := presentation
    presentation_carrier_eq := presentation_carrier_eq
    vertexRadius := vertexRadius
    vertexRadius_pos := fun _ => vertexR_pos
    vertexClosedDisks_disjoint := vertexClosedDisks_disjoint
    endpointIsolation := endpointIsolation
    vertexDisk_curve_eq := vertexDisk_curve_eq
    leftVertexSector := leftVertexSector
    rightVertexSector := rightVertexSector
    leftVertexSector_nonempty := hLne
    rightVertexSector_nonempty := hRne
    leftVertexSector_open := hLopen
    rightVertexSector_open := hRopen
    leftVertexSector_connected := hLconn
    rightVertexSector_connected := hRconn
    leftVertexSector_subset_disk := by
      intro gamma
      simpa [vertexRadius] using hLdisk gamma
    rightVertexSector_subset_disk := by
      intro gamma
      simpa [vertexRadius] using hRdisk gamma
    leftVertexSector_subset_complement := hLcomp
    rightVertexSector_subset_complement := hRcomp
    vertexSectors_disjoint := hdisj
    vertexDisk_complement_partition := by
      intro gamma
      simpa [vertexRadius] using hpartition gamma
    vertex_mem_leftSector_closure := hLclosure
    vertex_mem_rightSector_closure := hRclosure
    sourceAperture := sourceAperture
    targetAperture := targetAperture
    sourceAperture_pos := by
      intro gamma
      exact hAperturePos (J.successor.symm gamma)
    targetAperture_pos := hAperturePos
    terminalLeftCone_subset_leftSector := by
      intro gamma
      simpa [vertexRadius, targetAperture] using hterminalLeft gamma
    successorInitialLeftCone_subset_leftSector := by
      intro gamma
      simpa [vertexRadius, sourceAperture] using hsuccessorLeft gamma
    terminalRightCone_subset_rightSector := by
      intro gamma
      simpa [vertexRadius, targetAperture] using hterminalRight gamma
    successorInitialRightCone_subset_rightSector := by
      intro gamma
      simpa [vertexRadius, sourceAperture] using hsuccessorRight gamma
    eta := by sorry
    eta_pos := by sorry
    eta_lt_sourceRadius := by sorry
    eta_lt_targetRadius := by sorry
    controlRadii := by sorry
    source_controlRadius_lt := by sorry
    target_controlRadius_lt := by sorry
    source_controlBall_disjoint := by sorry
    target_controlBall_disjoint := by sorry
    middleSegments := by sorry
    forbiddenMargins := by sorry
    compatibleTubes := by sorry
    initialConeBound_lt_sourceAperture := by sorry
    terminalConeBound_lt_targetAperture := by sorry
    vertexLocalPieces := by sorry
    localSideData := by sorry
    source_leftPiece_subset_initialCone := by sorry
    target_leftPiece_subset_terminalCone := by sorry
    source_rightPiece_subset_reverseCone := by sorry
    target_rightPiece_subset_reverseCone := by sorry
    sideStrips := by sorry
    localLeftPiece_subset_leftStrip := by sorry
    localRightPiece_subset_rightStrip := by sorry
    collar_near_edgeArc := by sorry
    collar_disjoint_other_edgeArcs := by sorry
    leftStrip_subset_curve_complement := by sorry
    rightStrip_subset_curve_complement := by sorry
    leftSector_meets_terminalStrip := by sorry
    leftSector_meets_successorInitialStrip := by sorry
    rightSector_meets_terminalStrip := by sorry
    rightSector_meets_successorInitialStrip := by sorry
  }⟩
