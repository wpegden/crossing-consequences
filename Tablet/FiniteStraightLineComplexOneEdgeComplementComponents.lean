import Tablet.ComplementComponent
import Tablet.ComplementComponentAbsorbsConnectedSubset
import Tablet.ComplementComponentDisjointUnionRight
import Tablet.ComplementComponentsFiniteHitFamily
import Tablet.ConnectedSubsetContainedInUniqueComplementComponent
import Tablet.FinitePlanarClockwiseSuccessorSectors
import Tablet.FiniteStraightLineComplexCarrierCompact
import Tablet.OneEdgeEndpointGermPositiveRayDistinct
import Tablet.OneEdgeEndpointNonincidentFeatureSeparation
import Tablet.OneEdgeEndpointRadiusRefinement
import Tablet.OneEdgeMiddleParametersFromEndpointRadii
import Tablet.OneEdgeMiddleRectangleSidePieces
import Tablet.OneEdgeOldComponentBookkeeping
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: FiniteStraightLineComplexOneEdgeComplementComponents]
lemma FiniteStraightLineComplexOneEdgeComplementComponents
    (A : Set (EuclideanSpace ℝ (Fin 2)))
    (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (a b : EuclideanSpace ℝ (Fin 2))
    (hA :
      A =
        (V : Set (EuclideanSpace ℝ (Fin 2))) ∪
          ⋃ e : {e // e ∈ E}, segment ℝ e.1.1 e.1.2)
    (hEdgeSource :
      ∀ e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        e ∈ E → e.1 ∈ V)
    (hEdgeTarget :
      ∀ e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        e ∈ E → e.2 ∈ V)
    (hEdgeNondegenerate :
      ∀ e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        e ∈ E → e.1 ≠ e.2)
    (hNoVertexInEdgeInterior :
      ∀ e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        e ∈ E →
          ∀ v : EuclideanSpace ℝ (Fin 2),
            v ∈ V → v ∉ openSegment ℝ e.1 e.2)
    (hEdgeOpenInteriorsDisjoint :
      ∀ e f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        e ∈ E → f ∈ E → e ≠ f →
          Disjoint (openSegment ℝ e.1 e.2) (openSegment ℝ f.1 f.2))
    (haV : a ∈ V)
    (hbV : b ∈ V)
    (hab : a ≠ b)
    (hNewInteriorDisjoint : Disjoint (openSegment ℝ a b) A)
    (hFiniteA :
      ∃ comps : Finset (Set (EuclideanSpace ℝ (Fin 2))),
        (∀ C ∈ comps, ComplementComponent A C) ∧
          ∀ C : Set (EuclideanSpace ℝ (Fin 2)),
            ComplementComponent A C → C ∈ comps) :
    ∃ comps : Finset (Set (EuclideanSpace ℝ (Fin 2))),
      (∀ C ∈ comps, ComplementComponent (A ∪ segment ℝ a b) C) ∧
        ∀ C : Set (EuclideanSpace ℝ (Fin 2)),
          ComplementComponent (A ∪ segment ℝ a b) C → C ∈ comps := by
-- BODY
  have haA : a ∈ A := by
    rw [hA]
    exact Or.inl haV
  have hbA : b ∈ A := by
    rw [hA]
    exact Or.inl hbV
  rcases OneEdgeOldComponentBookkeeping A a b hab haA hbA hNewInteriorDisjoint with
    ⟨Csigma, hCsigma, hOpenSegment_Csigma, hUnique_Csigma, hOldComponentPersists⟩
  rcases OneEdgeEndpointNonincidentFeatureSeparation V E a
      hNoVertexInEdgeInterior haV with
    ⟨ρa, hρa_pos, hρa_vertices, hρa_nonincident_edges⟩
  have hEndpointA_germs :
      let Incident :=
        {e : {e // e ∈ E} // e.1.1 = a ∨ e.1.2 = a}
      let u : Option Incident → EuclideanSpace ℝ (Fin 2) :=
        fun i =>
          match i with
          | none => b - a
          | some e =>
              if e.1.1.1 = a then e.1.1.2 - a else e.1.1.1 - a
      (∀ i : Option Incident, u i ≠ 0) ∧
        (∀ {i j : Option Incident},
          (∃ t : ℝ, 0 < t ∧ u j = t • u i) → i = j) :=
    OneEdgeEndpointGermPositiveRayDistinct A V E a b hA hEdgeNondegenerate
      hEdgeOpenInteriorsDisjoint hab hNewInteriorDisjoint
  have hNewInteriorDisjoint_symm : Disjoint (openSegment ℝ b a) A := by
    simpa [openSegment_symm] using hNewInteriorDisjoint
  rcases OneEdgeEndpointNonincidentFeatureSeparation V E b
      hNoVertexInEdgeInterior hbV with
    ⟨ρb, hρb_pos, hρb_vertices, hρb_nonincident_edges⟩
  have hEndpointB_germs :
      let Incident :=
        {e : {e // e ∈ E} // e.1.1 = b ∨ e.1.2 = b}
      let u : Option Incident → EuclideanSpace ℝ (Fin 2) :=
        fun i =>
          match i with
          | none => a - b
          | some e =>
              if e.1.1.1 = b then e.1.1.2 - b else e.1.1.1 - b
      (∀ i : Option Incident, u i ≠ 0) ∧
        (∀ {i j : Option Incident},
          (∃ t : ℝ, 0 < t ∧ u j = t • u i) → i = j) :=
    OneEdgeEndpointGermPositiveRayDistinct A V E b a hA hEdgeNondegenerate
      hEdgeOpenInteriorsDisjoint hab.symm hNewInteriorDisjoint_symm
  rcases OneEdgeEndpointRadiusRefinement V E a b ρa ρb hab hρa_pos hρb_pos
      hρa_vertices hρa_nonincident_edges hρb_vertices hρb_nonincident_edges with
    ⟨ra, rb, hra_pos, hrb_pos, hra_le_ρa, hrb_le_ρb,
      hra_lt_third, hrb_lt_third, hradii_sum_lt,
      hra_vertices, hra_nonincident_edges, hrb_vertices, hrb_nonincident_edges⟩
  have hEndpointA_sectors := by
    let Incident :=
      {e : {e // e ∈ E} // e.1.1 = a ∨ e.1.2 = a}
    let u : Option Incident → EuclideanSpace ℝ (Fin 2) :=
      fun i =>
        match i with
        | none => b - a
        | some e =>
            if e.1.1.1 = a then e.1.1.2 - a else e.1.1.1 - a
    have hgerms :
        (∀ i : Option Incident, u i ≠ 0) ∧
          (∀ {i j : Option Incident},
            (∃ t : ℝ, 0 < t ∧ u j = t • u i) → i = j) := by
      simpa [Incident, u] using hEndpointA_germs
    exact
      FinitePlanarClockwiseSuccessorSectors
        (p := a) (ρ := ra) (u := u)
        (hρ := hra_pos) (hu := hgerms.1)
        (hposRayDistinct := by
          intro i j hsame
          exact hgerms.2 hsame)
  have hEndpointB_sectors := by
    let Incident :=
      {e : {e // e ∈ E} // e.1.1 = b ∨ e.1.2 = b}
    let u : Option Incident → EuclideanSpace ℝ (Fin 2) :=
      fun i =>
        match i with
        | none => a - b
        | some e =>
            if e.1.1.1 = b then e.1.1.2 - b else e.1.1.1 - b
    have hgerms :
        (∀ i : Option Incident, u i ≠ 0) ∧
          (∀ {i j : Option Incident},
            (∃ t : ℝ, 0 < t ∧ u j = t • u i) → i = j) := by
      simpa [Incident, u] using hEndpointB_germs
    exact
      FinitePlanarClockwiseSuccessorSectors
        (p := b) (ρ := rb) (u := u)
        (hρ := hrb_pos) (hu := hgerms.1)
        (hposRayDistinct := by
          intro i j hsame
          exact hgerms.2 hsame)
  have hAcompact : IsCompact A :=
    FiniteStraightLineComplexCarrierCompact A V E hA
  rcases OneEdgeMiddleParametersFromEndpointRadii a b ra rb hab hra_pos hrb_pos
      hradii_sum_lt with
    ⟨t0, t1, ht0_pos, ht01, ht1_lt, ht0_reaches_a, ht1_reaches_b,
      hline_t0_ball_a, hline_t1_ball_b, ht_mem_open⟩
  have hMiddleSubsegment_nonempty :
      (AffineMap.lineMap a b ''
        Set.Icc t0 t1).Nonempty := by
    refine ⟨AffineMap.lineMap a b ((t0 + t1) / 2), ?_⟩
    refine ⟨(t0 + t1) / 2, ?_, rfl⟩
    constructor <;> linarith
  have hMiddleSubsegment_compact :
      IsCompact
        (AffineMap.lineMap a b ''
          Set.Icc t0 t1) :=
    (isCompact_Icc.image AffineMap.lineMap_continuous)
  have hMiddleSubsegment_disjoint_A :
      Disjoint
        (AffineMap.lineMap a b ''
          Set.Icc t0 t1) A := by
    rw [Set.disjoint_left]
    intro x hx hxA
    rcases hx with ⟨t, ht, rfl⟩
    have ht_open : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ht_mem_open t ht
    have hxopen : AffineMap.lineMap a b t ∈ openSegment ℝ a b := by
      rw [openSegment_eq_image_lineMap]
      exact ⟨t, ht_open, rfl⟩
    exact (Set.disjoint_left.mp hNewInteriorDisjoint) hxopen hxA
  rcases PositiveSeparation hMiddleSubsegment_nonempty ⟨a, haA⟩
      hMiddleSubsegment_compact hAcompact hMiddleSubsegment_disjoint_A with
    ⟨δmid, hδmid_pos, hδmid_sep⟩
  rcases OneEdgeMiddleRectangleSidePieces A a b t0 t1 δmid hab
      ht0_pos ht01 ht1_lt hδmid_pos hδmid_sep with
    ⟨εmid, hεmid_pos, middleRect, middleLeft, middleRight,
      hmiddleRect_nonempty, hmiddleRect_open,
      hmiddleLeft_nonempty, hmiddleLeft_open, hmiddleLeft_connected,
      hmiddleRight_nonempty, hmiddleRight_open, hmiddleRight_connected,
      hmiddleLeft_subset_rect, hmiddleRight_subset_rect,
      hmiddleLeft_subset_compl, hmiddleRight_subset_compl, hmiddle_cover⟩
  -- The remaining proof is the local finite hitting family inside
  -- `Csigma \ openSegment ℝ a b`; old components outside `Csigma`, refined
  -- endpoint sector decompositions, and the middle rectangular side pieces
  -- are now handled.
  sorry
