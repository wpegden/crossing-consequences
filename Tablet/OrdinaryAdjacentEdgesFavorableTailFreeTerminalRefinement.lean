import Tablet.CollinearAdjacentSubsegmentsMeetAtEndpoint
import Tablet.OrdinaryAdjacentEdgesFavorableTailFreeCandidate
import Tablet.OrdinaryLabeledCrossingDiskDataExistsBelow
import Tablet.PolygonalArcEndpointGluedSegmentCertificates
import Tablet.PolygonalArcEndpointGluedSegmentTransfer
import Tablet.PolygonalArcFromEndpointGluedPieces
import Tablet.StraightSegmentPolygonalArc
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Tactic

open Classical
noncomputable section

set_option maxHeartbeats 4000000

-- [TABLET NODE: OrdinaryAdjacentEdgesFavorableTailFreeTerminalRefinement]
lemma OrdinaryAdjacentEdgesFavorableTailFreeTerminalRefinement
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G)
    (alpha beta : G.edgeFinset) (u : V)
    (hopen : forall p : EuclideanSpace ℝ (Fin 2),
      p ∈ D.crossingSet ->
        p ∈ (D.edgeArc alpha).relativeInterior ->
          p ∈ (D.edgeArc beta).relativeInterior ->
            exists i j : ℕ,
              exists (hi : i + 1 < (D.edgeArc alpha).vertices.length)
                (hj : j + 1 < (D.edgeArc beta).vertices.length),
                p ∈ openSegment ℝ (D.edgeArc alpha).vertices[i]
                    (D.edgeArc alpha).vertices[i + 1] ∧
                  p ∈ openSegment ℝ (D.edgeArc beta).vertices[j]
                    (D.edgeArc beta).vertices[j + 1]) :
    alpha ≠ beta ->
      u ∈ alpha.1 ->
        u ∈ beta.1 ->
          (exists p : EuclideanSpace ℝ (Fin 2),
            p ∈ D.crossingSet ∧
              p ∈ (D.edgeArc alpha).relativeInterior ∧
                p ∈ (D.edgeArc beta).relativeInterior) ->
            exists firstEdge secondEdge : G.edgeFinset,
              (firstEdge = alpha ∧ secondEdge = beta ∨
                firstEdge = beta ∧ secondEdge = alpha) ∧
              exists firstArc secondArc : PolygonalArc,
                firstArc.carrier = (D.edgeArc firstEdge).carrier ∧
                firstArc.relativeInterior =
                  (D.edgeArc firstEdge).relativeInterior ∧
                firstArc.source = D.vertexPlacement u ∧
                secondArc.carrier = (D.edgeArc secondEdge).carrier ∧
                secondArc.relativeInterior =
                  (D.edgeArc secondEdge).relativeInterior ∧
                secondArc.source = D.vertexPlacement u ∧
                exists x y y' : EuclideanSpace ℝ (Fin 2),
                  exists FirstCut : PolygonalArcPointCutData firstArc x,
                    exists SecondCut : PolygonalArcPointCutData secondArc x,
                      exists OutCut :
                        PolygonalArcPointCutData SecondCut.suffixArc y,
                        x ∈ D.crossingSet ∧
                        x ∈ (D.edgeArc firstEdge).relativeInterior ∧
                        x ∈ (D.edgeArc secondEdge).relativeInterior ∧
                        y ∈ (D.edgeArc secondEdge).relativeInterior ∧
                        y ≠ x ∧
                        OutCut.prefixArc.carrier = segment ℝ x y ∧
                        FirstCut.prefixArc.carrier ∩
                            SecondCut.prefixArc.carrier =
                          ({D.vertexPlacement u, x} : Set _) ∧
                        SecondCut.prefixArc.carrier ∩
                            OutCut.prefixArc.carrier = ({x} : Set _) ∧
                        Disjoint FirstCut.prefixArc.carrier
                          OutCut.suffixArc.carrier ∧
                        exists A B BplusOld RbetaOld HOld :
                            Set (EuclideanSpace ℝ (Fin 2)),
                          A = FirstCut.prefixArc.carrier ∧
                          B = SecondCut.prefixArc.carrier ∧
                          BplusOld = OutCut.prefixArc.carrier ∧
                          RbetaOld =
                            (D.edgeArc secondEdge).carrier \
                              ((B ∪ BplusOld) \ ({y} : Set _)) ∧
                          HOld =
                            (⋃ edge : G.edgeFinset,
                              if edge = firstEdge then
                                (D.edgeArc edge).carrier \
                                  (A \
                                    ({D.vertexPlacement u, x} : Set _))
                              else if edge = secondEdge then
                                (D.edgeArc edge).carrier \
                                  ((B \
                                      ({D.vertexPlacement u, x} : Set _)) ∪
                                    (BplusOld \ ({x, y} : Set _)))
                              else (D.edgeArc edge).carrier) ∪
                            {p | exists v : V,
                              v ≠ u ∧ p = D.vertexPlacement v} ∧
                          exists TailOld : BigonRerouteOrderedBetaTailData
                              G D secondEdge u y B BplusOld RbetaOld HOld,
                            (forall p, p ∈ BplusOld ->
                              p ∈ D.crossingSet -> p = x) ∧
                            (forall v : V,
                              D.vertexPlacement v ∈ BplusOld -> False) ∧
                            exists XA XB :
                                Finset (EuclideanSpace ℝ (Fin 2)),
                              (forall p, p ∈ XA ↔
                                p ∈ A \
                                    ({D.vertexPlacement u, x} : Set _) ∧
                                  p ∈ HOld) ∧
                              (forall p, p ∈ XB ↔
                                p ∈ B \
                                    ({D.vertexPlacement u, x} : Set _) ∧
                                  p ∈ HOld) ∧
                              XA.card ≤ XB.card ∧
                              exists hxDisk : x ∈ D.crossingSet,
                                exists Disk : OrdinaryLabeledCrossingDiskData
                                  G D ⟨x, hxDisk⟩,
                                ((Disk.firstEdge = firstEdge ∧
                                    Disk.secondEdge = secondEdge) ∨
                                  (Disk.firstEdge = secondEdge ∧
                                    Disk.secondEdge = firstEdge)) ∧
                                exists i j : ℕ,
                                  exists (hi : i + 1 <
                                      (D.edgeArc firstEdge).vertices.length)
                                    (hj : j + 1 <
                                      (D.edgeArc secondEdge).vertices.length),
                                    x ∈ openSegment ℝ
                                        (D.edgeArc firstEdge).vertices[i]
                                        (D.edgeArc firstEdge).vertices[i + 1] ∧
                                    x ∈ openSegment ℝ
                                        (D.edgeArc secondEdge).vertices[j]
                                        (D.edgeArc secondEdge).vertices[j + 1] ∧
                                    (¬ ∃ c : ℝ,
                                      (D.edgeArc secondEdge).vertices[j + 1] -
                                          (D.edgeArc secondEdge).vertices[j] =
                                        c •
                                          ((D.edgeArc firstEdge).vertices[i + 1] -
                                            (D.edgeArc firstEdge).vertices[i])) ∧
                                    y' ∈ openSegment ℝ x y ∧
                                    segment ℝ x y' ⊆
                                      Metric.ball x Disk.radius ∧
                                    exists Bplus Rbeta H :
                                        Set (EuclideanSpace ℝ (Fin 2)),
                                      Bplus = segment ℝ x y' ∧
                                      Rbeta = segment ℝ y' y ∪ RbetaOld ∧
                                      Rbeta =
                                        (D.edgeArc secondEdge).carrier \
                                          ((B ∪ Bplus) \
                                            ({y'} : Set _)) ∧
                                      H =
                                        (⋃ edge : G.edgeFinset,
                                          if edge = firstEdge then
                                            (D.edgeArc edge).carrier \
                                              (A \
                                                ({D.vertexPlacement u, x} :
                                                  Set _))
                                          else if edge = secondEdge then
                                            (D.edgeArc edge).carrier \
                                              ((B \
                                                  ({D.vertexPlacement u, x} :
                                                    Set _)) ∪
                                                (Bplus \
                                                  ({x, y'} : Set _)))
                                          else (D.edgeArc edge).carrier) ∪
                                        {p | exists v : V,
                                          v ≠ u ∧
                                            p = D.vertexPlacement v} ∧
                                      exists Tail :
                                          BigonRerouteOrderedBetaTailData
                                            G D secondEdge u y' B Bplus Rbeta H,
                                        Tail.tailArc.carrier =
                                          segment ℝ y' y ∪
                                            TailOld.tailArc.carrier ∧
                                        Disjoint A Tail.tailArc.carrier ∧
                                        (forall p, p ∈ Bplus ->
                                          p ∈ D.crossingSet -> p = x) ∧
                                        (forall v : V,
                                          D.vertexPlacement v ∈ Bplus ->
                                            False) ∧
                                        (forall p, p ∈ XA ↔
                                          p ∈ A \
                                              ({D.vertexPlacement u, x} :
                                                Set _) ∧
                                            p ∈ H) ∧
                                        (forall p, p ∈ XB ↔
                                          p ∈ B \
                                              ({D.vertexPlacement u, x} :
                                                Set _) ∧
                                            p ∈ H) ∧
                                        XA.card ≤ XB.card := by
-- BODY
  intro hab huAlpha huBeta hcross
  rcases OrdinaryAdjacentEdgesFavorableTailFreeCandidate
      G D alpha beta u hopen hab huAlpha huBeta hcross with
    ⟨firstEdge, secondEdge, hpair, firstArc, secondArc,
      hfirstCarrier, hfirstRelative, hfirstSource,
      hsecondCarrier, hsecondRelative, hsecondSource,
      x, y, FirstCut, SecondCut, OutCut,
      hxCross, hxFirst, hxSecond, hySecond, hyx,
      hOutCarrier, hFirstSecond, hSecondOut, hFirstTail,
      _XAraw, _XBraw, _hXAraw, _hXBraw, _hrawCard,
      A, B, BplusOld, RbetaOld, HOld,
      hA, hB, hBplusOld, hRbetaOld, hHOld,
      TailOld, hBplusOldCross, hBplusOldVertex,
      XA, XB, _hXAeq, _hXBsubset, hXASpecOld, hXBSpecOld, hcard⟩
  have hedges : firstEdge ≠ secondEdge := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  obtain ⟨Disk, _hDiskSmall⟩ :=
    OrdinaryLabeledCrossingDiskDataExistsBelow G D ⟨x, hxCross⟩ 1
      (by norm_num)
  have hownerFirst := Disk.owner_labels firstEdge hxFirst
  have hownerSecond := Disk.owner_labels secondEdge hxSecond
  have hDiskOwners :
      (Disk.firstEdge = firstEdge ∧ Disk.secondEdge = secondEdge) ∨
        (Disk.firstEdge = secondEdge ∧ Disk.secondEdge = firstEdge) := by
    rcases hownerFirst with hff | hfs <;>
      rcases hownerSecond with hsf | hss
    · exact False.elim (hedges (hff.trans hsf.symm))
    · exact Or.inl ⟨hff.symm, hss.symm⟩
    · exact Or.inr ⟨hsf.symm, hfs.symm⟩
    · exact False.elim (hedges (hfs.trans hss.symm))
  have hopenSelected :
      exists i j : ℕ,
        exists (hi : i + 1 < (D.edgeArc firstEdge).vertices.length)
          (hj : j + 1 < (D.edgeArc secondEdge).vertices.length),
          x ∈ openSegment ℝ (D.edgeArc firstEdge).vertices[i]
              (D.edgeArc firstEdge).vertices[i + 1] ∧
            x ∈ openSegment ℝ (D.edgeArc secondEdge).vertices[j]
              (D.edgeArc secondEdge).vertices[j + 1] := by
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hopen x hxCross hxFirst hxSecond
    · rcases hopen x hxCross hxSecond hxFirst with
        ⟨i, j, hi, hj, hxi, hxj⟩
      exact ⟨j, i, hj, hi, hxj, hxi⟩
  rcases hopenSelected with ⟨i, j, hi, hj, hxi, hxj⟩
  have open_index_unique (Q : PolygonalArc) :
      forall z a b (ha : a + 1 < Q.vertices.length)
        (hb : b + 1 < Q.vertices.length),
        z ∈ openSegment ℝ Q.vertices[a] Q.vertices[a + 1] ->
        z ∈ segment ℝ Q.vertices[b] Q.vertices[b + 1] -> a = b := by
    intro z a b ha hb hza hzb
    have habne : Q.vertices[a] ≠ Q.vertices[a + 1] := by
      intro heq
      have hidx := (Q.simple_vertices.getElem_inj_iff
        (i := a) (j := a + 1) (hi := by omega) (hj := ha)).1 heq
      omega
    have hzleft : z ≠ Q.vertices[a] := by
      intro hz
      subst z
      exact habne ((left_mem_openSegment_iff (𝕜 := ℝ)).1 hza)
    have hzright : z ≠ Q.vertices[a + 1] := by
      intro hz
      subst z
      exact habne ((right_mem_openSegment_iff (𝕜 := ℝ)).1 hza)
    rcases lt_trichotomy a b with hab' | rfl | hba
    · have hraw := Q.segment_intersections ha hb hab'
      have hzint : z ∈ segment ℝ Q.vertices[a] Q.vertices[a + 1] ∩
          segment ℝ Q.vertices[b] Q.vertices[b + 1] :=
        ⟨openSegment_subset_segment ℝ _ _ hza, hzb⟩
      by_cases hadj : b = a + 1
      · rw [hraw, if_pos hadj] at hzint
        exact False.elim (hzright (by simpa [hadj] using hzint))
      · rw [hraw, if_neg hadj] at hzint
        exact False.elim hzint
    · rfl
    · have hraw := Q.segment_intersections hb ha hba
      have hzint : z ∈ segment ℝ Q.vertices[b] Q.vertices[b + 1] ∩
          segment ℝ Q.vertices[a] Q.vertices[a + 1] :=
        ⟨hzb, openSegment_subset_segment ℝ _ _ hza⟩
      by_cases hadj : a = b + 1
      · rw [hraw, if_pos hadj] at hzint
        exact False.elim (hzleft (by simpa [hadj] using hzint))
      · rw [hraw, if_neg hadj] at hzint
        exact False.elim hzint
  rcases D.transverse_intersections hedges hxFirst hxSecond with
    ⟨i0, j0, hi0, hj0, hxi0, hxj0, htrans0⟩
  have hii : i0 = i :=
    (open_index_unique (D.edgeArc firstEdge) x i i0 hi hi0 hxi hxi0).symm
  have hjj : j0 = j :=
    (open_index_unique (D.edgeArc secondEdge) x j j0 hj hj0 hxj hxj0).symm
  have htrans : ¬ ∃ c : ℝ,
      (D.edgeArc secondEdge).vertices[j + 1] -
          (D.edgeArc secondEdge).vertices[j] =
        c • ((D.edgeArc firstEdge).vertices[i + 1] -
          (D.edgeArc firstEdge).vertices[i]) := by
    simpa [hii, hjj] using htrans0
  have hxy : x ≠ y := hyx.symm
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  let t : ℝ := min (1 / 2) (Disk.radius / (2 * dist x y))
  have htpos : 0 < t := by
    dsimp [t]
    exact lt_min (by norm_num)
      (div_pos Disk.firstBranch.radius_pos (by positivity))
  have htlehalf : t ≤ 1 / 2 := by
    exact min_le_left _ _
  have htlt : t < 1 := htlehalf.trans_lt (by norm_num)
  let y' : EuclideanSpace ℝ (Fin 2) := AffineMap.lineMap x y t
  have hy'open : y' ∈ openSegment ℝ x y := by
    exact lineMap_mem_openSegment (𝕜 := ℝ) x y ⟨htpos, htlt⟩
  have hy'neX : y' ≠ x := by
    intro h
    have hxopen : x ∈ openSegment ℝ x y := h ▸ hy'open
    exact hxy ((left_mem_openSegment_iff (𝕜 := ℝ)).1 hxopen)
  have hy'neY : y' ≠ y := by
    intro h
    have hyopen : y ∈ openSegment ℝ x y := h ▸ hy'open
    exact hxy ((right_mem_openSegment_iff (𝕜 := ℝ)).1 hyopen)
  have hy'ball : y' ∈ Metric.ball x Disk.radius := by
    rw [Metric.mem_ball]
    dsimp [y']
    rw [dist_lineMap_left, Real.norm_of_nonneg htpos.le]
    have htbound : t ≤ Disk.radius / (2 * dist x y) := min_le_right _ _
    have hden : 0 < 2 * dist x y := by positivity
    have htwice : t * (2 * dist x y) ≤ Disk.radius :=
      (le_div_iff₀ hden).mp htbound
    nlinarith [Disk.firstBranch.radius_pos]
  have hsegmentBall : segment ℝ x y' ⊆ Metric.ball x Disk.radius :=
    (convex_ball x Disk.radius).segment_subset
      (Metric.mem_ball_self Disk.firstBranch.radius_pos) hy'ball
  have hy'seg : y' ∈ segment ℝ x y :=
    openSegment_subset_segment ℝ x y hy'open
  have hnewSubsetOld : segment ℝ x y' ⊆ BplusOld := by
    rw [hBplusOld, hOutCarrier]
    exact (convex_segment x y).segment_subset
      (left_mem_segment ℝ x y) hy'seg
  have hresidualSubsetOld : segment ℝ y' y ⊆ BplusOld := by
    rw [hBplusOld, hOutCarrier]
    exact (convex_segment x y).segment_subset hy'seg
      (right_mem_segment ℝ x y)
  let zeroParam : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let cutParam : Set.Icc (0 : ℝ) 1 := ⟨t, htpos.le, htlt.le⟩
  let oneParam : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hAdjacent :
      segment ℝ x y' ∩ segment ℝ y' y = ({y'} : Set _) := by
    have hraw := CollinearAdjacentSubsegmentsMeetAtEndpoint x y hxy
      zeroParam cutParam oneParam htpos htlt
    simpa [zeroParam, cutParam, oneParam, y'] using hraw
  have hSegmentDecomp :
      segment ℝ x y = segment ℝ x y' ∪ segment ℝ y' y := by
    apply Set.Subset.antisymm
    · intro p hp
      by_cases hpx : p = x
      · left
        simpa [hpx] using left_mem_segment ℝ x y'
      by_cases hpy : p = y
      · right
        simpa [hpy] using right_mem_segment ℝ y' y
      have hpopen : p ∈ openSegment ℝ x y :=
        mem_openSegment_of_ne_left_right (Ne.symm hpx) (Ne.symm hpy) hp
      have hy'range : y' ∈ Set.range
          (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
        exact ⟨t, rfl⟩
      have hpPieces := openSegment_subset_union x y hy'range hpopen
      rcases hpPieces with hpEq | hpLeft | hpRight
      · subst p
        exact Or.inl (right_mem_segment ℝ x y')
      · exact Or.inl (openSegment_subset_segment ℝ x y' hpLeft)
      · exact Or.inr (openSegment_subset_segment ℝ y' y hpRight)
    · intro p hp
      rcases hp with hp | hp
      · exact (convex_segment x y).segment_subset
          (left_mem_segment ℝ x y) hy'seg hp
      · exact (convex_segment x y).segment_subset hy'seg
          (right_mem_segment ℝ x y) hp
  have hBInterOld : B ∩ BplusOld = ({x} : Set _) := by
    rw [hB, hBplusOld, hSecondOut]
  have hxOld : x ∈ BplusOld := by
    rw [hBplusOld, hOutCarrier]
    exact left_mem_segment ℝ x y
  have hyOld : y ∈ BplusOld := by
    rw [hBplusOld, hOutCarrier]
    exact right_mem_segment ℝ x y
  have hy'Old : y' ∈ BplusOld := hnewSubsetOld
    (right_mem_segment ℝ x y')
  have hyNotB : y ∉ B := by
    intro hyB
    have hyx' : y = x := by
      have : y ∈ ({x} : Set _) := hBInterOld ▸ ⟨hyB, hyOld⟩
      simpa using this
    exact hyx hyx'
  have hy'NotB : y' ∉ B := by
    intro hy'B
    have hy'x : y' = x := by
      have : y' ∈ ({x} : Set _) := hBInterOld ▸ ⟨hy'B, hy'Old⟩
      simpa using this
    exact hy'neX hy'x
  have hxNotResidual : x ∉ segment ℝ y' y := by
    intro hxResidual
    have hxAtCut : x = y' := by
      have : x ∈ ({y'} : Set _) := hAdjacent ▸
        ⟨left_mem_segment ℝ x y', hxResidual⟩
      simpa using this
    exact hy'neX hxAtCut.symm
  have hyNotNew : y ∉ segment ℝ x y' := by
    intro hyNew
    have hyAtCut : y = y' := by
      have : y ∈ ({y'} : Set _) := hAdjacent ▸
        ⟨hyNew, right_mem_segment ℝ y' y⟩
      simpa using this
    exact hy'neY hyAtCut.symm
  have hOldTailCarrier : TailOld.tailArc.carrier = RbetaOld :=
    TailOld.carrier_eq
  have hOldTailInter :
      TailOld.tailArc.carrier ∩ (B ∪ BplusOld) = ({y} : Set _) :=
    TailOld.meets_removed_subarc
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
  have hResidualTail :
      segment ℝ y' y ∩ TailOld.tailArc.carrier = ({y} : Set _) := by
    ext p
    constructor
    · rintro ⟨hpResidual, hpTail⟩
      have hpOld : p ∈ BplusOld := hresidualSubsetOld hpResidual
      have hpAtY : p ∈ ({y} : Set _) := hOldTailInter ▸
        ⟨hpTail, Or.inr hpOld⟩
      exact hpAtY
    · intro hp
      have hpy : p = y := by simpa using hp
      subst p
      refine ⟨right_mem_segment ℝ y' y, ?_⟩
      have hs := arc_source_mem_carrier TailOld.tailArc
      simpa [TailOld.source_eq] using hs
  rcases StraightSegmentPolygonalArc y' y hy'neY with
    ⟨Residual, hResidualSource, hResidualTarget,
      hResidualCarrier, hResidualInterior⟩
  have hResidualTailArc :
      Residual.carrier ∩ TailOld.tailArc.carrier = ({y} : Set _) := by
    simpa [hResidualCarrier] using hResidualTail
  let pieces : List PolygonalArc := [Residual, TailOld.tailArc]
  have hsuccessive :
      forall n (hn : n + 1 < pieces.length),
        (pieces[n]).target = (pieces[n + 1]).source := by
    intro n hn
    have hn0 : n = 0 := by simp [pieces] at hn; omega
    subst n
    simpa [pieces, hResidualTarget] using TailOld.source_eq.symm
  have hsegmentCerts :=
    PolygonalArcEndpointGluedSegmentCertificates pieces hsuccessive
      (by
        intro n hn
        have hn0 : n = 0 := by simp [pieces] at hn; omega
        subst n
        intro p hp
        change p ∈ Residual.carrier ∩ TailOld.tailArc.carrier at hp
        change p ∈ ({Residual.target} : Set _)
        rw [hResidualTailArc] at hp
        simpa [hResidualTarget] using hp)
      (by
        intro k l hk hl hkl
        simp [pieces] at hk hl
        omega)
  have htransfer :=
    PolygonalArcEndpointGluedSegmentTransfer pieces hsuccessive
  have hnondegenerate :
      forall k
        (hk : k + 1 < (PolygonalArcEndpointGluedVertices pieces).length),
        (PolygonalArcEndpointGluedVertices pieces)[k] ≠
          (PolygonalArcEndpointGluedVertices pieces)[k + 1] := by
    intro k hk heq
    rcases htransfer.2 k hk with
      ⟨piece, _hpiece, m, hm, hmatch | hmatch⟩
    · have hlocal : piece.vertices[m] = piece.vertices[m + 1] := by
        calc
          piece.vertices[m] =
              (PolygonalArcEndpointGluedVertices pieces)[k] := hmatch.1.symm
          _ = (PolygonalArcEndpointGluedVertices pieces)[k + 1] := heq
          _ = piece.vertices[m + 1] := hmatch.2
      exact (Nat.ne_of_lt (by omega : m < m + 1))
        ((piece.simple_vertices.getElem_inj_iff
          (i := m) (j := m + 1) (hi := by omega) (hj := hm)).1 hlocal)
    · have hlocal : piece.vertices[m] = piece.vertices[m + 1] := by
        calc
          piece.vertices[m] =
              (PolygonalArcEndpointGluedVertices pieces)[k + 1] := hmatch.2.symm
          _ = (PolygonalArcEndpointGluedVertices pieces)[k] := heq.symm
          _ = piece.vertices[m + 1] := hmatch.1
      exact (Nat.ne_of_lt (by omega : m < m + 1))
        ((piece.simple_vertices.getElem_inj_iff
          (i := m) (j := m + 1) (hi := by omega) (hj := hm)).1 hlocal)
  have arc_ends_ne (Q : PolygonalArc) : Q.source ≠ Q.target := by
    intro heq
    have hlen := Q.length_ge_two
    have hzero : Q.vertices[0] = Q.source := by
      have hh := Q.source_eq_head
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
      exact Option.some.inj hh
    have hlast : Q.vertices[Q.vertices.length - 1] = Q.target := by
      have hh := Q.target_eq_last
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hh
      exact Option.some.inj hh
    have hidx := (Q.simple_vertices.getElem_inj_iff
      (i := 0) (j := Q.vertices.length - 1)
      (hi := by omega) (hj := by omega)).1 (by rw [hzero, hlast, heq])
    omega
  have hpieceAvoids : forall piece, piece ∈ pieces ->
      Disjoint piece.relativeInterior
        ({y', D.vertexPlacement TailOld.farEndpoint} : Set _) := by
    intro piece hpiece
    simp [pieces] at hpiece
    rcases hpiece with hpiece | hpiece
    · subst piece
      rw [Set.disjoint_left]
      intro p hp hpEnd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpEnd
      rcases hpEnd with hpSource | hpFar
      · have hpOpen : p ∈ openSegment ℝ y' y := by
          simpa [hResidualInterior] using hp
        have hy'Open : y' ∈ openSegment ℝ y' y := by
          simpa [hpSource] using hpOpen
        exact hy'neY ((left_mem_openSegment_iff (𝕜 := ℝ)).1 hy'Open)
      · have hpResidual : D.vertexPlacement TailOld.farEndpoint ∈
            Residual.carrier := by
          rw [← hpFar]
          exact (Residual.relativeInterior_eq ▸ hp).1
        have hpTail : D.vertexPlacement TailOld.farEndpoint ∈
            TailOld.tailArc.carrier := by
          have ht := arc_target_mem_carrier TailOld.tailArc
          simpa [TailOld.target_eq] using ht
        have hpAtY : D.vertexPlacement TailOld.farEndpoint = y := by
          have : D.vertexPlacement TailOld.farEndpoint ∈ ({y} : Set _) :=
            hResidualTailArc ▸ ⟨hpResidual, hpTail⟩
          simpa using this
        apply arc_ends_ne TailOld.tailArc
        rw [TailOld.source_eq, TailOld.target_eq, hpAtY]
    · subst piece
      rw [Set.disjoint_left]
      intro p hp hpEnd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpEnd
      rcases hpEnd with hpCut | hpFar
      · subst p
        have hpResidual : y' ∈ Residual.carrier := by
          have hs := arc_source_mem_carrier Residual
          simpa [hResidualSource] using hs
        have hpTail : y' ∈ TailOld.tailArc.carrier := by
          exact (TailOld.tailArc.relativeInterior_eq ▸ hp).1
        have hy'eq : y' = y := by
          have : y' ∈ ({y} : Set _) := hResidualTailArc ▸
            ⟨hpResidual, hpTail⟩
          simpa using this
        exact hy'neY hy'eq
      · rw [TailOld.tailArc.relativeInterior_eq] at hp
        exact hp.2 (by simp [hpFar, TailOld.target_eq])
  rcases PolygonalArcFromEndpointGluedPieces
      (pieces := pieces) (source := y')
      (target := D.vertexPlacement TailOld.farEndpoint)
      (hpieces := by simp [pieces])
      (first_source := by
        intro piece hhead
        have hpiece : piece = Residual := by
          simpa [pieces] using Option.some.inj hhead.symm
        subst piece
        exact hResidualSource)
      (last_target := by
        intro piece hlast
        have hpiece : TailOld.tailArc = piece := by
          have : some TailOld.tailArc = some piece := by
            simpa [pieces] using hlast
          exact Option.some.inj this
        subst piece
        exact TailOld.target_eq)
      (successive_attach := hsuccessive)
      (glued_segment_endpoints_distinct := hnondegenerate)
      (adjacent_segment_intersections := hsegmentCerts.1)
      (nonadjacent_segment_disjoint := by
        intro k l hk hl hkl
        exact hsegmentCerts.2 hk hl hkl)
      (piece_relativeInterior_avoids_endpoints := hpieceAvoids) with
    ⟨TailArc, _hTailVertices, hTailSource, hTailTarget,
      hTailCarrierPieces, hTailInteriorPieces,
      hPieceInterior, _hPieceSegment, _hSegmentPiece⟩
  have hTailCarrier :
      TailArc.carrier = segment ℝ y' y ∪ TailOld.tailArc.carrier := by
    simpa [pieces, hResidualCarrier] using hTailCarrierPieces
  let Bplus : Set (EuclideanSpace ℝ (Fin 2)) := segment ℝ x y'
  let Rbeta : Set (EuclideanSpace ℝ (Fin 2)) :=
    segment ℝ y' y ∪ RbetaOld
  let H : Set (EuclideanSpace ℝ (Fin 2)) :=
    (⋃ edge : G.edgeFinset,
      if edge = firstEdge then
        (D.edgeArc edge).carrier \
          (A \ ({D.vertexPlacement u, x} : Set _))
      else if edge = secondEdge then
        (D.edgeArc edge).carrier \
          ((B \ ({D.vertexPlacement u, x} : Set _)) ∪
            (Bplus \ ({x, y'} : Set _)))
      else (D.edgeArc edge).carrier) ∪
    {p | exists v : V, v ≠ u ∧ p = D.vertexPlacement v}
  have hBplusOldCarrier : BplusOld ⊆ (D.edgeArc secondEdge).carrier := by
    intro p hp
    have hpOut : p ∈ OutCut.prefixArc.carrier := hBplusOld ▸ hp
    have hpSecondSuffix : p ∈ SecondCut.suffixArc.carrier :=
      OutCut.prefix_carrier_subset hpOut
    have hpSecond : p ∈ secondArc.carrier :=
      SecondCut.suffix_carrier_subset hpSecondSuffix
    simpa [hsecondCarrier] using hpSecond
  have hRbetaExact :
      Rbeta = (D.edgeArc secondEdge).carrier \
        ((B ∪ Bplus) \ ({y'} : Set _)) := by
    ext p
    constructor
    · intro hp
      rcases hp with hpResidual | hpOldTail
      · refine ⟨hBplusOldCarrier (hresidualSubsetOld hpResidual), ?_⟩
        rintro ⟨hpB | hpNew, hpNeCut⟩
        · have hpx : p = x := by
            have : p ∈ ({x} : Set _) := hBInterOld ▸
              ⟨hpB, hresidualSubsetOld hpResidual⟩
            simpa using this
          exact hxNotResidual (hpx ▸ hpResidual)
        · have hpAtCut : p = y' := by
            have : p ∈ ({y'} : Set _) := hAdjacent ▸
              ⟨hpNew, hpResidual⟩
            simpa using this
          exact hpNeCut (by simp [hpAtCut])
      · have hpTailCarrier : p ∈ TailOld.tailArc.carrier := by
          rw [hOldTailCarrier]
          exact hpOldTail
        refine ⟨TailOld.carrier_subset_old_beta hpTailCarrier, ?_⟩
        rintro ⟨hpB | hpNew, _hpNeCut⟩
        · have hpAtY : p = y := by
            have : p ∈ ({y} : Set _) := hOldTailInter ▸
              ⟨hpTailCarrier, Or.inl hpB⟩
            simpa using this
          exact hyNotB (hpAtY ▸ hpB)
        · have hpNewOld : p ∈ BplusOld := hnewSubsetOld hpNew
          have hpAtY : p = y := by
            have : p ∈ ({y} : Set _) := hOldTailInter ▸
              ⟨hpTailCarrier, Or.inr hpNewOld⟩
            simpa using this
          exact hyNotNew (hpAtY ▸ hpNew)
    · rintro ⟨hpOldCarrier, hpNotRemoved⟩
      by_cases hpOldTail : p ∈ RbetaOld
      · exact Or.inr hpOldTail
      have hpRemovedOld : p ∈ (B ∪ BplusOld) \ ({y} : Set _) := by
        by_contra hpNot
        apply hpOldTail
        rw [hRbetaOld]
        exact ⟨hpOldCarrier, hpNot⟩
      rcases hpRemovedOld.1 with hpB | hpBplus
      · by_cases hpCut : p = y'
        · exact False.elim (hy'NotB (hpCut ▸ hpB))
        · exact False.elim (hpNotRemoved ⟨Or.inl hpB, by simpa using hpCut⟩)
      · have hpSeg : p ∈ segment ℝ x y := by
          rw [← hOutCarrier, ← hBplusOld]
          exact hpBplus
        rw [hSegmentDecomp] at hpSeg
        rcases hpSeg with hpNew | hpResidual
        · by_cases hpCut : p = y'
          · exact Or.inl (by simpa [hpCut] using left_mem_segment ℝ y' y)
          · exact False.elim
              (hpNotRemoved ⟨Or.inr hpNew, by simpa using hpCut⟩)
        · exact Or.inl hpResidual
  have hTailCarrierRbeta : TailArc.carrier = Rbeta := by
    rw [hTailCarrier]
    simp only [Rbeta]
    rw [hOldTailCarrier]
  have carrierRelativeOfNotVertex
      (p : EuclideanSpace ℝ (Fin 2))
      (hpNotVertex : forall v : V, p ≠ D.vertexPlacement v)
      (edge : G.edgeFinset) (hp : p ∈ (D.edgeArc edge).carrier) :
      p ∈ (D.edgeArc edge).relativeInterior := by
    rw [(D.edgeArc edge).relativeInterior_eq]
    refine ⟨hp, ?_⟩
    rcases D.edgeArc_endpoints edge with ⟨a, b, _hab, _he, hends⟩
    rcases hends with hends | hends
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hpNotVertex a (h.trans hends.1),
        fun h => hpNotVertex b (h.trans hends.2)⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h => hpNotVertex b (h.trans hends.1),
        fun h => hpNotVertex a (h.trans hends.2)⟩
  have hTailRelative :
      TailArc.relativeInterior ⊆ (D.edgeArc secondEdge).relativeInterior := by
    intro p hp
    have hpEnds : p ∉
        ({y', D.vertexPlacement TailOld.farEndpoint} : Set _) := by
      have hp' := hp
      rw [hTailInteriorPieces] at hp'
      exact hp'.2
    have hpCarrier : p ∈ TailArc.carrier :=
      (TailArc.relativeInterior_eq ▸ hp).1
    rw [hTailCarrier] at hpCarrier
    rcases hpCarrier with hpResidual | hpOldTail
    · apply carrierRelativeOfNotVertex p
      · intro v hpv
        exact hBplusOldVertex v
          (hpv ▸ hresidualSubsetOld hpResidual)
      · exact hBplusOldCarrier (hresidualSubsetOld hpResidual)
    · by_cases hpy : p = y
      · simpa [hpy] using hySecond
      · apply TailOld.relativeInterior_subset_old_beta
        rw [TailOld.tailArc.relativeInterior_eq]
        refine ⟨hpOldTail, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨by simpa [TailOld.source_eq] using hpy, ?_⟩
        intro hpFar
        apply hpEnds
        exact Or.inr (hpFar.trans TailOld.target_eq)
  have hTailRemoved :
      TailArc.carrier ∩ (B ∪ Bplus) = ({y'} : Set _) := by
    ext p
    constructor
    · rintro ⟨hpTail, hpRemoved⟩
      rcases hpRemoved with hpB | hpNew
      · rw [hTailCarrier] at hpTail
        rcases hpTail with hpResidual | hpOldTail
        · have hpx : p = x := by
            have : p ∈ ({x} : Set _) := hBInterOld ▸
              ⟨hpB, hresidualSubsetOld hpResidual⟩
            simpa using this
          exact False.elim (hxNotResidual (hpx ▸ hpResidual))
        · have hpAtY : p = y := by
            have : p ∈ ({y} : Set _) := hOldTailInter ▸
              ⟨hpOldTail, Or.inl hpB⟩
            simpa using this
          exact False.elim (hyNotB (hpAtY ▸ hpB))
      · rw [hTailCarrier] at hpTail
        rcases hpTail with hpResidual | hpOldTail
        · have hpAtCut : p = y' := by
            have : p ∈ ({y'} : Set _) := hAdjacent ▸
              ⟨hpNew, hpResidual⟩
            simpa using this
          simpa [hpAtCut]
        · have hpAtY : p = y := by
            have : p ∈ ({y} : Set _) := hOldTailInter ▸
              ⟨hpOldTail, Or.inr (hnewSubsetOld hpNew)⟩
            simpa using this
          exact False.elim (hyNotNew (hpAtY ▸ hpNew))
    · intro hp
      have hpy' : p = y' := by simpa using hp
      subst p
      refine ⟨?_, Or.inr (right_mem_segment ℝ x y')⟩
      rw [hTailCarrier]
      exact Or.inl (left_mem_segment ℝ y' y)
  have hOutSuffixRbeta : OutCut.suffixArc.carrier = RbetaOld := by
    rw [hRbetaOld]
    ext p
    constructor
    · intro hpTail
      have hpSecondSuffix : p ∈ SecondCut.suffixArc.carrier :=
        OutCut.suffix_carrier_subset hpTail
      have hpSecond : p ∈ secondArc.carrier :=
        SecondCut.suffix_carrier_subset hpSecondSuffix
      refine ⟨by simpa [hsecondCarrier] using hpSecond, ?_⟩
      rintro ⟨hpB | hpOld, hpNeY⟩
      · have hpInter : p ∈ SecondCut.prefixArc.carrier ∩
            SecondCut.suffixArc.carrier := by
          exact ⟨hB ▸ hpB, hpSecondSuffix⟩
        have hpx : p = x := by
          have : p ∈ ({x} : Set _) := SecondCut.carrier_intersection ▸ hpInter
          simpa using this
        have hxOut : x ∈ OutCut.prefixArc.carrier := by
          have hs := arc_source_mem_carrier OutCut.prefixArc
          simpa [OutCut.prefix_source, SecondCut.suffix_source] using hs
        have hxBoth : x ∈ OutCut.prefixArc.carrier ∩
            OutCut.suffixArc.carrier := ⟨hxOut, hpx ▸ hpTail⟩
        have hxy' : x = y := by
          have : x ∈ ({y} : Set _) := OutCut.carrier_intersection ▸ hxBoth
          simpa using this
        exact hxy hxy'
      · have hpInter : p ∈ OutCut.prefixArc.carrier ∩
            OutCut.suffixArc.carrier := ⟨hBplusOld ▸ hpOld, hpTail⟩
        have hpy : p = y := by
          have : p ∈ ({y} : Set _) := OutCut.carrier_intersection ▸ hpInter
          simpa using this
        exact hpNeY (by simp [hpy])
    · rintro ⟨hpOldCarrier, hpNotRemoved⟩
      have hpSecond : p ∈ secondArc.carrier := by
        simpa [hsecondCarrier] using hpOldCarrier
      rw [SecondCut.carrier_decomposition] at hpSecond
      rcases hpSecond with hpB | hpSuffix
      · exfalso
        apply hpNotRemoved
        refine ⟨Or.inl (hB ▸ hpB), ?_⟩
        intro hpy
        have : p = y := by simpa using hpy
        exact hyNotB (this ▸ (hB ▸ hpB))
      · rw [OutCut.carrier_decomposition] at hpSuffix
        rcases hpSuffix with hpOldPrefix | hpTail
        · by_cases hpy : p = y
          · subst p
            have hs := arc_source_mem_carrier OutCut.suffixArc
            simpa [OutCut.suffix_source] using hs
          · exfalso
            exact hpNotRemoved
              ⟨Or.inr (hBplusOld ▸ hpOldPrefix), by simpa using hpy⟩
        · exact hpTail
  have hOldTailOut : TailOld.tailArc.carrier = OutCut.suffixArc.carrier := by
    rw [hOldTailCarrier, hOutSuffixRbeta]
  have hAInterOld : A ∩ BplusOld = ({x} : Set _) := by
    ext p
    constructor
    · rintro ⟨hpA, hpOld⟩
      have hpNotVertex : forall v : V, p ≠ D.vertexPlacement v := by
        intro v hpv
        exact hBplusOldVertex v (hpv ▸ hpOld)
      have hpFirstCarrier : p ∈ (D.edgeArc firstEdge).carrier := by
        have hpFirstArc : p ∈ firstArc.carrier :=
          FirstCut.prefix_carrier_subset (hA ▸ hpA)
        simpa [hfirstCarrier] using hpFirstArc
      have hpFirstRel := carrierRelativeOfNotVertex p hpNotVertex
        firstEdge hpFirstCarrier
      have hpSecondRel := carrierRelativeOfNotVertex p hpNotVertex
        secondEdge (hBplusOldCarrier hpOld)
      have hpCross : p ∈ D.crossingSet :=
        (D.crossingSet_spec p).2
          ⟨firstEdge, secondEdge, hedges, hpFirstRel, hpSecondRel⟩
      have hpx := hBplusOldCross p hpOld hpCross
      simpa [hpx]
    · intro hp
      have hpx : p = x := by simpa using hp
      subst p
      refine ⟨?_, hxOld⟩
      rw [hA]
      have ht := arc_target_mem_carrier FirstCut.prefixArc
      simpa [FirstCut.prefix_target] using ht
  have hATail : Disjoint A TailArc.carrier := by
    rw [Set.disjoint_left]
    intro p hpA hpTail
    rw [hTailCarrier] at hpTail
    rcases hpTail with hpResidual | hpOldTail
    · have hpx : p = x := by
        have : p ∈ ({x} : Set _) := hAInterOld ▸
          ⟨hpA, hresidualSubsetOld hpResidual⟩
        simpa using this
      exact hxNotResidual (hpx ▸ hpResidual)
    · have hpOut : p ∈ OutCut.suffixArc.carrier := by
        rw [← hOldTailOut]
        exact hpOldTail
      exact (Set.disjoint_left.mp
        (hFirstTail.mono_left (by simpa [hA]))) hpA hpOut
  let Bremoved : Set (EuclideanSpace ℝ (Fin 2)) :=
    B \ ({D.vertexPlacement u, x} : Set _)
  let OldPlusRemoved : Set (EuclideanSpace ℝ (Fin 2)) :=
    BplusOld \ ({x, y} : Set _)
  let NewPlusRemoved : Set (EuclideanSpace ℝ (Fin 2)) :=
    Bplus \ ({x, y'} : Set _)
  have hSecondRetained :
      (D.edgeArc secondEdge).carrier \ (Bremoved ∪ NewPlusRemoved) =
        ((D.edgeArc secondEdge).carrier \
          (Bremoved ∪ OldPlusRemoved)) ∪ segment ℝ y' y := by
    ext p
    constructor
    · rintro ⟨hpCarrier, hpAvoidNew⟩
      by_cases hpAvoidOld : p ∉ Bremoved ∪ OldPlusRemoved
      · exact Or.inl ⟨hpCarrier, hpAvoidOld⟩
      · have hpOldRemoved : p ∈ Bremoved ∪ OldPlusRemoved :=
          Classical.byContradiction fun h => hpAvoidOld h
        rcases hpOldRemoved with hpBremoved | hpOldPlus
        · exact False.elim (hpAvoidNew (Or.inl hpBremoved))
        · have hpOld : p ∈ BplusOld := hpOldPlus.1
          have hpNotEnds : p ∉ ({x, y} : Set _) := hpOldPlus.2
          have hpSeg : p ∈ segment ℝ x y := by
            rw [← hOutCarrier, ← hBplusOld]
            exact hpOld
          rw [hSegmentDecomp] at hpSeg
          rcases hpSeg with hpNew | hpResidual
          · by_cases hpCut : p = y'
            · exact Or.inr (hpCut ▸ left_mem_segment ℝ y' y)
            · exfalso
              apply hpAvoidNew
              apply Or.inr
              refine ⟨hpNew, ?_⟩
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨by
                intro hpx
                exact hpNotEnds (by simp [hpx]), hpCut⟩
          · exact Or.inr hpResidual
    · intro hp
      rcases hp with hpOldRetained | hpResidual
      · refine ⟨hpOldRetained.1, ?_⟩
        rintro (hpBremoved | hpNewRemoved)
        · exact hpOldRetained.2 (Or.inl hpBremoved)
        · apply hpOldRetained.2
          apply Or.inr
          refine ⟨hnewSubsetOld hpNewRemoved.1, ?_⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          have hpNewEnds : p ≠ x ∧ p ≠ y' := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              using hpNewRemoved.2
          refine ⟨hpNewEnds.1, ?_⟩
          intro hpy
          exact hyNotNew (hpy ▸ hpNewRemoved.1)
      · refine ⟨hBplusOldCarrier (hresidualSubsetOld hpResidual), ?_⟩
        rintro (hpBremoved | hpNewRemoved)
        · have hpB : p ∈ B := hpBremoved.1
          have hpx : p = x := by
            have : p ∈ ({x} : Set _) := hBInterOld ▸
              ⟨hpB, hresidualSubsetOld hpResidual⟩
            simpa using this
          exact hxNotResidual (hpx ▸ hpResidual)
        · have hpAtCut : p = y' := by
            have : p ∈ ({y'} : Set _) := hAdjacent ▸
              ⟨hpNewRemoved.1, hpResidual⟩
            simpa using this
          exact hpNewRemoved.2 (by simp [hpAtCut])
  have hHDecomp : H = HOld ∪ segment ℝ y' y := by
    ext p
    constructor
    · intro hp
      rcases hp with hpEdges | hpVertex
      · rcases Set.mem_iUnion.mp hpEdges with ⟨edge, hpEdge⟩
        by_cases heFirst : edge = firstEdge
        · left
          rw [hHOld]
          left
          apply Set.mem_iUnion.mpr
          exact ⟨edge, by simpa [H, heFirst] using hpEdge⟩
        · rw [if_neg heFirst] at hpEdge
          by_cases heSecond : edge = secondEdge
          · subst edge
            rw [if_pos rfl] at hpEdge
            have hpNewSecond : p ∈
                (D.edgeArc secondEdge).carrier \
                  (Bremoved ∪ NewPlusRemoved) := by
              simpa [Bremoved, NewPlusRemoved] using hpEdge
            rw [hSecondRetained] at hpNewSecond
            rcases hpNewSecond with hpOldSecond | hpResidual
            · left
              rw [hHOld]
              left
              apply Set.mem_iUnion.mpr
              refine ⟨secondEdge, ?_⟩
              rw [if_neg hedges.symm, if_pos rfl]
              simpa [Bremoved, OldPlusRemoved] using hpOldSecond
            · exact Or.inr hpResidual
          · left
            rw [hHOld]
            left
            apply Set.mem_iUnion.mpr
            refine ⟨edge, ?_⟩
            rw [if_neg heFirst, if_neg heSecond]
            simpa [H, heFirst, heSecond] using hpEdge
      · left
        rw [hHOld]
        exact Or.inr hpVertex
    · intro hp
      rcases hp with hpOld | hpResidual
      · rw [hHOld] at hpOld
        rcases hpOld with hpEdges | hpVertex
        · rcases Set.mem_iUnion.mp hpEdges with ⟨edge, hpEdge⟩
          left
          apply Set.mem_iUnion.mpr
          by_cases heFirst : edge = firstEdge
          · exact ⟨edge, by simpa [H, heFirst] using hpEdge⟩
          · rw [if_neg heFirst] at hpEdge
            by_cases heSecond : edge = secondEdge
            · subst edge
              rw [if_pos rfl] at hpEdge
              have hpOldSecond : p ∈
                  (D.edgeArc secondEdge).carrier \
                    (Bremoved ∪ OldPlusRemoved) := by
                simpa [Bremoved, OldPlusRemoved] using hpEdge
              have hpNewSecond : p ∈
                  (D.edgeArc secondEdge).carrier \
                    (Bremoved ∪ NewPlusRemoved) := by
                rw [hSecondRetained]
                exact Or.inl hpOldSecond
              refine ⟨secondEdge, ?_⟩
              rw [if_neg hedges.symm, if_pos rfl]
              simpa [Bremoved, NewPlusRemoved] using hpNewSecond
            · refine ⟨edge, ?_⟩
              rw [if_neg heFirst, if_neg heSecond]
              simpa [H, heFirst, heSecond] using hpEdge
        · exact Or.inr hpVertex
      · left
        apply Set.mem_iUnion.mpr
        refine ⟨secondEdge, ?_⟩
        rw [if_neg hedges.symm, if_pos rfl]
        have hpNewSecond : p ∈
            (D.edgeArc secondEdge).carrier \
              (Bremoved ∪ NewPlusRemoved) := by
          rw [hSecondRetained]
          exact Or.inr hpResidual
        simpa [Bremoved, NewPlusRemoved] using hpNewSecond
  have hTailOldCarrierSubset :
      TailArc.carrier ⊆ (D.edgeArc secondEdge).carrier := by
    intro p hp
    rw [hTailCarrier] at hp
    rcases hp with hpResidual | hpOldTail
    · exact hBplusOldCarrier (hresidualSubsetOld hpResidual)
    · exact TailOld.carrier_subset_old_beta hpOldTail
  have hTailH : TailArc.carrier ⊆ H := by
    intro p hp
    rw [hHDecomp]
    rw [hTailCarrier] at hp
    rcases hp with hpResidual | hpOldTail
    · exact Or.inr hpResidual
    · exact Or.inl (TailOld.carrier_subset_H hpOldTail)
  let Tail : BigonRerouteOrderedBetaTailData
      G D secondEdge u y' B Bplus Rbeta H :=
    { tailArc := TailArc
      farEndpoint := TailOld.farEndpoint
      u_mem_beta := TailOld.u_mem_beta
      farEndpoint_mem_beta := TailOld.farEndpoint_mem_beta
      farEndpoint_ne_u := TailOld.farEndpoint_ne_u
      source_eq := hTailSource
      target_eq := hTailTarget
      carrier_eq := hTailCarrierRbeta
      carrier_subset_old_beta := hTailOldCarrierSubset
      relativeInterior_subset_old_beta := hTailRelative
      meets_removed_subarc := hTailRemoved
      carrier_subset_H := hTailH
      old_orientation_compatible := by
        constructor
        · intro hs
          rw [hTailTarget, ← TailOld.target_eq]
          exact TailOld.old_orientation_compatible.1 hs
        · intro ht
          rw [hTailTarget, ← TailOld.target_eq]
          exact TailOld.old_orientation_compatible.2 ht }
  have hBplusCross : forall p, p ∈ Bplus ->
      p ∈ D.crossingSet -> p = x := by
    intro p hp hpCross
    exact hBplusOldCross p (hnewSubsetOld hp) hpCross
  have hBplusVertex : forall v : V,
      D.vertexPlacement v ∈ Bplus -> False := by
    intro v hp
    exact hBplusOldVertex v (hnewSubsetOld hp)
  have hAResidual : Disjoint A (segment ℝ y' y) := by
    apply hATail.mono_right
    intro p hp
    rw [hTailCarrier]
    exact Or.inl hp
  have hBResidual : Disjoint B (segment ℝ y' y) := by
    rw [Set.disjoint_left]
    intro p hpB hpResidual
    have hpx : p = x := by
      have : p ∈ ({x} : Set _) := hBInterOld ▸
        ⟨hpB, hresidualSubsetOld hpResidual⟩
      simpa using this
    exact hxNotResidual (hpx ▸ hpResidual)
  have hXASpec : forall p, p ∈ XA ↔
      p ∈ A \ ({D.vertexPlacement u, x} : Set _) ∧ p ∈ H := by
    intro p
    rw [hXASpecOld p]
    constructor
    · rintro ⟨hpA, hpOld⟩
      refine ⟨hpA, ?_⟩
      rw [hHDecomp]
      exact Or.inl hpOld
    · rintro ⟨hpA, hpH⟩
      refine ⟨hpA, ?_⟩
      rw [hHDecomp] at hpH
      rcases hpH with hpOld | hpResidual
      · exact hpOld
      · exact False.elim
          ((Set.disjoint_left.mp hAResidual hpA.1) hpResidual)
  have hXBSpec : forall p, p ∈ XB ↔
      p ∈ B \ ({D.vertexPlacement u, x} : Set _) ∧ p ∈ H := by
    intro p
    rw [hXBSpecOld p]
    constructor
    · rintro ⟨hpB, hpOld⟩
      refine ⟨hpB, ?_⟩
      rw [hHDecomp]
      exact Or.inl hpOld
    · rintro ⟨hpB, hpH⟩
      refine ⟨hpB, ?_⟩
      rw [hHDecomp] at hpH
      rcases hpH with hpOld | hpResidual
      · exact hpOld
      · exact False.elim
          ((Set.disjoint_left.mp hBResidual hpB.1) hpResidual)
  refine ⟨firstEdge, secondEdge, hpair, firstArc, secondArc,
    hfirstCarrier, hfirstRelative, hfirstSource,
    hsecondCarrier, hsecondRelative, hsecondSource,
    x, y, y', FirstCut, SecondCut, OutCut,
    hxCross, hxFirst, hxSecond, hySecond, hyx,
    hOutCarrier, hFirstSecond, hSecondOut, hFirstTail,
    A, B, BplusOld, RbetaOld, HOld,
    hA, hB, hBplusOld, hRbetaOld, hHOld,
    TailOld, hBplusOldCross, hBplusOldVertex,
    XA, XB, hXASpecOld, hXBSpecOld, hcard,
    hxCross, Disk, hDiskOwners, i, j, hi, hj, hxi, hxj, htrans,
    hy'open, hsegmentBall, Bplus, Rbeta, H, rfl, rfl,
    hRbetaExact, rfl, Tail, ?_, hATail, hBplusCross, hBplusVertex,
    hXASpec, hXBSpec, hcard⟩
  simpa [Tail] using hTailCarrier
