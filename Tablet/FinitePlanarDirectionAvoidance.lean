import Tablet.Preamble
import Mathlib.GroupTheory.CosetCover
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

open Classical
noncomputable section

-- [TABLET NODE: FinitePlanarDirectionAvoidance]
lemma FinitePlanarDirectionAvoidance
    (p : EuclideanSpace ℝ (Fin 2))
    (V : Finset (EuclideanSpace ℝ (Fin 2)))
    (E : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧
        (∀ v ∈ V, u ∉ ℝ ∙ (v - p)) ∧
          ∀ e ∈ E, u ∉ ℝ ∙ (e.2 - e.1) := by
-- BODY
  let badVectors : Finset (EuclideanSpace ℝ (Fin 2)) :=
    insert 0 (V.image (fun v => v - p) ∪ E.image (fun e => e.2 - e.1))
  let badLines : Finset (Subspace ℝ (EuclideanSpace ℝ (Fin 2))) :=
    badVectors.image (fun v => ℝ ∙ v)
  have hproper : (⊤ : Subspace ℝ (EuclideanSpace ℝ (Fin 2))) ∉ badLines := by
    intro htop
    rcases Finset.mem_image.mp htop with ⟨v, _hv, hvtop⟩
    by_cases hv : v = 0
    · subst v
      simp at hvtop
    · have hrank := congrArg
        (fun W : Subspace ℝ (EuclideanSpace ℝ (Fin 2)) => Module.finrank ℝ W)
        hvtop
      dsimp at hrank
      rw [finrank_span_singleton hv, finrank_top] at hrank
      norm_num at hrank
  have hcover :
      (⋃ L ∈ badLines, (L : Set (EuclideanSpace ℝ (Fin 2)))) ≠ Set.univ :=
    Subspace.biUnion_ne_univ_of_top_notMem hproper
  have hexists :
      ∃ u : EuclideanSpace ℝ (Fin 2),
        u ∉ ⋃ L ∈ badLines, (L : Set (EuclideanSpace ℝ (Fin 2))) := by
    by_contra hnone
    push Not at hnone
    apply hcover
    exact Set.eq_univ_of_forall hnone
  obtain ⟨u, hu⟩ := hexists
  have huLine : ∀ v ∈ badVectors, u ∉ ℝ ∙ v := by
    intro v hv huv
    apply hu
    rw [Set.mem_iUnion]
    refine ⟨ℝ ∙ v, ?_⟩
    rw [Set.mem_iUnion]
    exact ⟨Finset.mem_image.mpr ⟨v, hv, rfl⟩, huv⟩
  have hu0 : u ≠ 0 := by
    intro huEq
    have : u ∈ ℝ ∙ (0 : EuclideanSpace ℝ (Fin 2)) := by simp [huEq]
    exact huLine 0 (by simp [badVectors]) this
  refine ⟨u, hu0, ?_, ?_⟩
  · intro v hv
    apply huLine (v - p)
    dsimp [badVectors]
    exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_union.mpr <|
      Or.inl <| Finset.mem_image.mpr ⟨v, hv, rfl⟩
  · intro e he
    apply huLine (e.2 - e.1)
    dsimp [badVectors]
    exact Finset.mem_insert.mpr <| Or.inr <| Finset.mem_union.mpr <|
      Or.inr <| Finset.mem_image.mpr ⟨e, he, rfl⟩
