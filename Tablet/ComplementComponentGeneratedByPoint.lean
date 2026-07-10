import Tablet.ComplementComponent

open Classical
noncomputable section

-- [TABLET NODE: ComplementComponentGeneratedByPoint]
lemma ComplementComponentGeneratedByPoint
    (K : Set (EuclideanSpace ℝ (Fin 2))) :
    (∀ p, p ∈ Kᶜ →
        ComplementComponent K (connectedComponentIn Kᶜ p) ∧
          p ∈ connectedComponentIn Kᶜ p) ∧
      (∀ C D : Set (EuclideanSpace ℝ (Fin 2)),
        ComplementComponent K C → ComplementComponent K D →
          C ∩ D = ∅ ∨ C = D) ∧
      (∀ p, p ∈ Kᶜ →
        ∃ C : Set (EuclideanSpace ℝ (Fin 2)), ComplementComponent K C ∧ p ∈ C) := by
-- BODY
  have generated :
      ∀ p, p ∈ Kᶜ →
        ComplementComponent K (connectedComponentIn Kᶜ p) ∧
          p ∈ connectedComponentIn Kᶜ p := by
    intro p hp
    have hmem : p ∈ connectedComponentIn Kᶜ p := mem_connectedComponentIn hp
    have hconn : IsConnected (connectedComponentIn Kᶜ p) :=
      isConnected_connectedComponentIn_iff.mpr hp
    refine ⟨?_, hmem⟩
    refine ⟨⟨p, hmem⟩, connectedComponentIn_subset Kᶜ p, hconn, ?_⟩
    intro C hCnon hCsub hCconn hsubset
    exact hCconn.isPreconnected.subset_connectedComponentIn (hsubset hmem) hCsub
  have disjoint_or_equal :
      ∀ C D : Set (EuclideanSpace ℝ (Fin 2)),
        ComplementComponent K C → ComplementComponent K D →
          C ∩ D = ∅ ∨ C = D := by
    intro C D hC hD
    by_cases hmeet : (C ∩ D).Nonempty
    · right
      have hUnionNonempty : (C ∪ D).Nonempty := hC.1.mono (by
        intro x hx
        exact Or.inl hx)
      have hUnionSub : C ∪ D ⊆ Kᶜ := Set.union_subset hC.2.1 hD.2.1
      have hUnionConn : IsConnected (C ∪ D) :=
        hC.2.2.1.union hmeet hD.2.2.1
      have hUnionSubsetC : C ∪ D ⊆ C :=
        hC.2.2.2 (C ∪ D) hUnionNonempty hUnionSub hUnionConn (by
          intro x hx
          exact Or.inl hx)
      have hUnionSubsetD : C ∪ D ⊆ D :=
        hD.2.2.2 (C ∪ D) hUnionNonempty hUnionSub hUnionConn (by
          intro x hx
          exact Or.inr hx)
      exact subset_antisymm
        (by
          intro x hx
          exact hUnionSubsetD (Or.inl hx))
        (by
          intro x hx
          exact hUnionSubsetC (Or.inr hx))
    · left
      exact Set.not_nonempty_iff_eq_empty.mp hmeet
  have covers :
      ∀ p, p ∈ Kᶜ →
        ∃ C : Set (EuclideanSpace ℝ (Fin 2)), ComplementComponent K C ∧ p ∈ C := by
    intro p hp
    exact ⟨connectedComponentIn Kᶜ p, (generated p hp).1, (generated p hp).2⟩
  exact ⟨generated, disjoint_or_equal, covers⟩
