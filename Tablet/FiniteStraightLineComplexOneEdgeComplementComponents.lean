import Tablet.ComplementComponent
import Tablet.ComplementComponentAbsorbsConnectedSubset
import Tablet.ComplementComponentDisjointUnionRight
import Tablet.ComplementComponentsFiniteHitFamily
import Tablet.ConnectedSubsetContainedInUniqueComplementComponent
import Tablet.FinitePlanarClockwiseSuccessorSectors
import Tablet.OneEdgeEndpointGermPositiveRayDistinct
import Tablet.OneEdgeEndpointNonincidentFeatureSeparation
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
        (p := a) (ρ := ρa) (u := u)
        (hρ := hρa_pos) (hu := hgerms.1)
        (hposRayDistinct := by
          intro i j hsame
          exact hgerms.2 hsame)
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
        (p := b) (ρ := ρb) (u := u)
        (hρ := hρb_pos) (hu := hgerms.1)
        (hposRayDistinct := by
          intro i j hsame
          exact hgerms.2 hsame)
  -- The remaining proof is the local finite hitting family inside
  -- `Csigma \ openSegment ℝ a b`; old components outside `Csigma` and the
  -- finite endpoint germ sector decompositions are now handled.
  sorry
