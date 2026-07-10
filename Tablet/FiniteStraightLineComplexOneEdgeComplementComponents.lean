import Tablet.ComplementComponent
import Tablet.ComplementComponentAbsorbsConnectedSubset
import Tablet.ComplementComponentDisjointUnionRight
import Tablet.ComplementComponentsFiniteHitFamily
import Tablet.ConnectedSubsetContainedInUniqueComplementComponent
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
  -- The remaining proof is the local finite hitting family inside
  -- `Csigma \ openSegment ℝ a b`; old components outside `Csigma` are now handled.
  sorry
