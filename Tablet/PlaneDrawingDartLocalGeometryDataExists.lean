import Tablet.ConnectedSubsetContainedInUniqueComplementComponent
import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.DartSuccessorFromLocalClockwiseNext
import Tablet.DrawingFaceComponent
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.OrdinaryDrawingSegmentDirectionsNotSamePositiveRay
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PlaneDrawingDartArcData
import Tablet.PlaneDrawingDartFirstGermsForRadii
import Tablet.PlaneDrawingDartSectorWitnessData
import Tablet.PlaneDrawingDartSideStripData
import Tablet.PlaneDrawingDartSourceEndpointRayCovers
import Tablet.PlaneDrawingDartUnitFirstGermsForRadii
import Tablet.PlaneDrawingDartVertexStarData
import Tablet.PlaneDrawingSelectedEdgeAwayFromEndpointCompact
import Tablet.PolygonalArc
import Tablet.PolygonalArcCarrierCompact
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointCaps
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcInitialEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalArcOpenSegmentSubsetRelativeInterior
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalArcSourceEndpointRayCover
import Tablet.PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingDartLocalGeometryDataExists]
lemma PlaneDrawingDartLocalGeometryDataExists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (A : PlaneDrawingDartArcData G D) :
    ∃ B : PlaneDrawingDartVertexStarData G D A,
      ∃ S : PlaneDrawingDartSideStripData G D A B,
        Nonempty (PlaneDrawingDartSectorWitnessData G D A B S) := by
-- BODY
  classical
  have hSuccessorAssembly :
      ∀ (clockwiseNext : ∀ v : V, Equiv.Perm {d : G.Dart // d.toProd.1 = v}),
        (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
          clockwiseNext v d = d ↔
            ∀ e : {d : G.Dart // d.toProd.1 = v}, e = d) →
          ∃ successor : Equiv.Perm G.Dart,
            (∀ d : G.Dart, (successor d).toProd.1 = d.toProd.2) ∧
              (∀ d : G.Dart,
                successor d =
                  (clockwiseNext d.toProd.2
                    ⟨d.symm, by simp [SimpleGraph.Dart.symm]⟩).1) ∧
              (∀ d : G.Dart,
                (∀ e : {e : G.Dart // e.toProd.1 = d.toProd.2}, e.1 = d.symm) →
                  successor d = d.symm) := by
    intro clockwiseNext hnext
    exact DartSuccessorFromLocalClockwiseNext G clockwiseNext hnext
  have hUnitFirstGermsForRadii :
      ∀ (R : V → ℝ), (∀ v : V, 0 < R v) →
        (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
          R v ≤ ‖(A.dartArc d.1).vertices[1]'(Nat.lt_of_succ_le
              (A.dartArc d.1).length_ge_two) -
            D.vertexPlacement v‖) →
        ∃ germDirection :
            ∀ v : V, {d : G.Dart // d.toProd.1 = v} →
              EuclideanSpace ℝ (Fin 2),
          ∃ radialGerm :
            ∀ v : V, {d : G.Dart // d.toProd.1 = v} →
              Set (EuclideanSpace ℝ (Fin 2)),
            (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
              germDirection v d ≠ 0) ∧
            (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
              ∃ r : ℝ, 0 < r ∧ r ≤ R v ∧
                radialGerm v d =
                  openSegment ℝ (D.vertexPlacement v)
                    (D.vertexPlacement v + r • germDirection v d)) ∧
            (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
              radialGerm v d ⊆ (D.edgeArc (A.dartEdge d.1)).carrier) ∧
            (∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
              radialGerm v d ⊆ Metric.ball (D.vertexPlacement v) (R v)) := by
    intro R hR hRle
    exact PlaneDrawingDartUnitFirstGermsForRadii G D A R hR hRle
  obtain ⟨sourceRayRadius, sourceRayRadius_pos, sourceRayRadius_cover⟩ :=
    PlaneDrawingDartSourceEndpointRayCovers G D A
  let firstSegmentNorm :
      ∀ v : V, {d : G.Dart // d.toProd.1 = v} → ℝ :=
    fun v d =>
      ‖(A.dartArc d.1).vertices[1]'(Nat.lt_of_succ_le
          (A.dartArc d.1).length_ge_two) - D.vertexPlacement v‖
  have firstSegmentNorm_pos :
      ∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
        0 < firstSegmentNorm v d := by
    intro v d
    dsimp [firstSegmentNorm]
    apply norm_pos_iff.mpr
    let γ : PolygonalArc := A.dartArc d.1
    have hfirst : 1 < γ.vertices.length := Nat.lt_of_succ_le γ.length_ge_two
    have hzero : 0 < γ.vertices.length := by
      have hlen := γ.length_ge_two
      omega
    have hsource_vertex : γ.vertices[0] = γ.source := by
      have hget : γ.vertices[0]? = some γ.vertices[0] :=
        List.getElem?_eq_getElem hzero
      rw [← List.head?_eq_getElem?, γ.source_eq_head] at hget
      exact Option.some.inj hget.symm
    have hsource_v : γ.source = D.vertexPlacement v := by
      simpa [γ, d.2] using A.dartArc_source d.1
    have hzero_vertex : γ.vertices[0] = D.vertexPlacement v := by
      simpa [hsource_v] using hsource_vertex
    intro hq
    have h1eq0 : γ.vertices[1] = γ.vertices[0] := by
      have h1eqv : γ.vertices[1] = D.vertexPlacement v := by
        have htmp : γ.vertices[1] - D.vertexPlacement v = 0 := by
          simpa [γ] using hq
        exact sub_eq_zero.mp htmp
      exact h1eqv.trans hzero_vertex.symm
    have hidx : (1 : ℕ) = 0 := by
      exact γ.simple_vertices.getElem_inj_iff.mp h1eq0
    omega
  let localDiskRadius : V → ℝ := fun v =>
    if h : Nonempty {d : G.Dart // d.toProd.1 = v} then
      min 1
        (min
          (Finset.univ.inf'
            (show (Finset.univ : Finset {d : G.Dart // d.toProd.1 = v}).Nonempty from by
              rcases h with ⟨d⟩
              exact ⟨d, Finset.mem_univ d⟩)
            (sourceRayRadius v))
          (Finset.univ.inf'
            (show (Finset.univ : Finset {d : G.Dart // d.toProd.1 = v}).Nonempty from by
              rcases h with ⟨d⟩
              exact ⟨d, Finset.mem_univ d⟩)
            (firstSegmentNorm v)))
    else
      1
  have localDiskRadius_pos : ∀ v : V, 0 < localDiskRadius v := by
    intro v
    by_cases hv : Nonempty {d : G.Dart // d.toProd.1 = v}
    · dsimp [localDiskRadius]
      rw [dif_pos hv]
      refine lt_min zero_lt_one ?_
      refine lt_min ?_ ?_
      · exact (Finset.lt_inf'_iff _).2 (by
          intro d _hd
          exact sourceRayRadius_pos v d)
      · exact (Finset.lt_inf'_iff _).2 (by
          intro d _hd
          exact firstSegmentNorm_pos v d)
    · dsimp [localDiskRadius]
      rw [dif_neg hv]
      norm_num
  have localDiskRadius_le_sourceRayRadius :
      ∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
        localDiskRadius v ≤ sourceRayRadius v d := by
    intro v d
    have hv : Nonempty {d : G.Dart // d.toProd.1 = v} := ⟨d⟩
    dsimp [localDiskRadius]
    rw [dif_pos hv]
    exact (min_le_right 1 _).trans
      ((min_le_left _ _).trans
        (Finset.inf'_le (f := sourceRayRadius v) (Finset.mem_univ d)))
  have localDiskRadius_le_firstSegmentNorm :
      ∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
        localDiskRadius v ≤ firstSegmentNorm v d := by
    intro v d
    have hv : Nonempty {d : G.Dart // d.toProd.1 = v} := ⟨d⟩
    dsimp [localDiskRadius]
    rw [dif_pos hv]
    exact (min_le_right 1 _).trans
      ((min_le_right _ _).trans
        (Finset.inf'_le (f := firstSegmentNorm v) (Finset.mem_univ d)))
  have localDisk_sourceRay_cover :
      ∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
        let γ := A.dartArc d.1
        let hfirst : 1 < γ.vertices.length :=
          Nat.lt_of_succ_le γ.length_ge_two
        Metric.ball (D.vertexPlacement v) (localDiskRadius v) ∩
            (D.edgeArc (A.dartEdge d.1)).carrier ⊆
          {x | ∃ c : ℝ, 0 ≤ c ∧
            x = D.vertexPlacement v +
              c • (γ.vertices[1]'hfirst - D.vertexPlacement v)} := by
    intro v d
    dsimp
    intro x hx
    have hxball :
        x ∈ Metric.ball (D.vertexPlacement v) (sourceRayRadius v d) := by
      exact Metric.mem_ball.mpr
        (lt_of_lt_of_le (Metric.mem_ball.mp hx.1)
          (localDiskRadius_le_sourceRayRadius v d))
    exact sourceRayRadius_cover v d ⟨hxball, hx.2⟩
  obtain ⟨germDirection, radialGerm, germDirection_ne_zero,
      radialGerm_eq_openSegment, radialGerm_subset_dartArc,
      radialGerm_subset_localDisk⟩ :=
    hUnitFirstGermsForRadii localDiskRadius localDiskRadius_pos (by
      intro v d
      simpa [firstSegmentNorm] using localDiskRadius_le_firstSegmentNorm v d)
  have hLocalCyclicPerm :
      ∀ v : V,
        ∃ p : Equiv.Perm {d : G.Dart // d.toProd.1 = v},
          ∀ x : {d : G.Dart // d.toProd.1 = v}, p x = x ↔
            ∀ y : {d : G.Dart // d.toProd.1 = v}, y = x := by
    intro v
    classical
    let α := {d : G.Dart // d.toProd.1 = v}
    change ∃ p : Equiv.Perm α, ∀ x : α, p x = x ↔ ∀ y : α, y = x
    by_cases hα : Nonempty α
    · let n := Fintype.card α
      have hnpos : 0 < n := Fintype.card_pos_iff.mpr hα
      haveI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
      let shift : Equiv.Perm (Fin n) :=
        { toFun := fun i => i + 1
          invFun := fun i => i - 1
          left_inv := by
            intro i
            simp
          right_inv := by
            intro i
            simp }
      let e : α ≃ Fin n := Fintype.equivFin α
      let p : Equiv.Perm α := e.trans (shift.trans e.symm)
      refine ⟨p, ?_⟩
      intro x
      constructor
      · intro hpx y
        have hshift : shift (e x) = e x := by
          have := congrArg e hpx
          simpa [p, Equiv.trans_apply] using this
        have hnle : n ≤ 1 := by
          have hone_zero : (1 : Fin n) = 0 := by
            apply add_left_cancel (a := e x)
            calc
              e x + 1 = e x := by simpa [shift] using hshift
              _ = e x + 0 := by simp
          have hdiv : n ∣ 1 := by
            simpa using (Fin.natCast_eq_zero (a := 1) (n := n)).mp hone_zero
          exact Nat.le_of_dvd (by norm_num) hdiv
        apply e.injective
        apply Fin.ext
        dsimp [n] at hnle
        omega
      · intro hall
        exact hall (p x)
    · exact ⟨1, by
        intro x
        exact False.elim (hα ⟨x⟩)⟩
  let clockwiseNext :
      ∀ v : V, Equiv.Perm {d : G.Dart // d.toProd.1 = v} :=
    fun v => Classical.choose (hLocalCyclicPerm v)
  have clockwiseNext_eq_self_iff_isolated :
      ∀ (v : V) (d : {d : G.Dart // d.toProd.1 = v}),
        clockwiseNext v d = d ↔
          ∀ e : {d : G.Dart // d.toProd.1 = v}, e = d := by
    intro v d
    exact Classical.choose_spec (hLocalCyclicPerm v) d
  let fullClockwiseTurn : V → ℝ := fun _ => 2
  let clockwiseTurn :
      ∀ v : V, {d : G.Dart // d.toProd.1 = v} →
        {d : G.Dart // d.toProd.1 = v} → ℝ :=
    fun _ d e => if e = d then 2 else 1
  have fullClockwiseTurn_pos : ∀ v : V, 0 < fullClockwiseTurn v := by
    intro v
    norm_num [fullClockwiseTurn]
  have clockwiseTurn_pos :
      ∀ (v : V) (d e : {d : G.Dart // d.toProd.1 = v}),
        0 < clockwiseTurn v d e := by
    intro v d e
    by_cases h : e = d
    · simp [clockwiseTurn, h]
    · simp [clockwiseTurn, h]
  have clockwiseTurn_le_full :
      ∀ (v : V) (d e : {d : G.Dart // d.toProd.1 = v}),
        clockwiseTurn v d e ≤ fullClockwiseTurn v := by
    intro v d e
    by_cases h : e = d
    · simp [clockwiseTurn, fullClockwiseTurn, h]
    · simp [clockwiseTurn, fullClockwiseTurn, h]
  have clockwiseTurn_full_iff_same :
      ∀ (v : V) (d e : {d : G.Dart // d.toProd.1 = v}),
        clockwiseTurn v d e = fullClockwiseTurn v ↔ e = d := by
    intro v d e
    by_cases h : e = d
    · simp [clockwiseTurn, fullClockwiseTurn, h]
    · simp [clockwiseTurn, fullClockwiseTurn, h]
  have clockwiseNext_first_after :
      ∀ (v : V) (d e : {d : G.Dart // d.toProd.1 = v}),
        e ≠ d → clockwiseTurn v d (clockwiseNext v d) ≤ clockwiseTurn v d e := by
    intro v d e hed
    have hnext_ne : clockwiseNext v d ≠ d := by
      intro hfix
      have hsingle :=
        (clockwiseNext_eq_self_iff_isolated v d).1 hfix
      exact hed (hsingle e)
    have hnext_turn : clockwiseTurn v d (clockwiseNext v d) = 1 := by
      simp [clockwiseTurn, hnext_ne]
    have he_turn : clockwiseTurn v d e = 1 := by
      simp [clockwiseTurn, hed]
    rw [hnext_turn, he_turn]
  obtain ⟨successor, successor_tail, successor_eq_clockwiseNext,
      successor_single_incident⟩ :=
    hSuccessorAssembly clockwiseNext clockwiseNext_eq_self_iff_isolated
  let B : PlaneDrawingDartVertexStarData G D A :=
    { localDiskRadius := localDiskRadius
      localDiskRadius_pos := localDiskRadius_pos
      germDirection := germDirection
      germDirection_ne_zero := germDirection_ne_zero
      radialGerm := radialGerm
      radialGerm_eq_openSegment := radialGerm_eq_openSegment
      radialGerm_subset_dartArc := radialGerm_subset_dartArc
      localDisk_meets_drawing_only_incident_germs := by
        intro v
        apply Set.Subset.antisymm
        · intro x hx
          sorry
        · intro x hx
          rcases hx with hxcenter | hxgerm
          · rcases hxcenter with rfl
            constructor
            · exact Metric.mem_ball_self (x := D.vertexPlacement v)
                (ε := localDiskRadius v) (localDiskRadius_pos v)
            · rw [OrdinaryDrawingImage]
              exact Or.inl ⟨v, rfl⟩
          · rcases Set.mem_iUnion.mp hxgerm with ⟨d, hxd⟩
            constructor
            · exact radialGerm_subset_localDisk v d hxd
            · rw [OrdinaryDrawingImage]
              exact Or.inr
                (Set.mem_iUnion.2 ⟨A.dartEdge d.1, radialGerm_subset_dartArc v d hxd⟩)
      clockwiseNext := clockwiseNext
      fullClockwiseTurn := fullClockwiseTurn
      fullClockwiseTurn_pos := fullClockwiseTurn_pos
      clockwiseTurn := clockwiseTurn
      clockwiseTurn_pos := clockwiseTurn_pos
      clockwiseTurn_le_full := clockwiseTurn_le_full
      clockwiseTurn_full_iff_same := clockwiseTurn_full_iff_same
      clockwiseNext_first_after := clockwiseNext_first_after
      clockwiseNext_eq_self_iff_isolated := clockwiseNext_eq_self_iff_isolated
      successor := successor
      successor_tail := successor_tail
      successor_eq_clockwiseNext := successor_eq_clockwiseNext
      successor_single_incident := successor_single_incident }
  refine ⟨B, ?_⟩
  sorry
