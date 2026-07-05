import Tablet.PolygonalPath
import Tablet.FinitePolygonalSet
import Tablet.PolygonalPathInGeneralPosition
import Tablet.SingletonPathInGeneralPosition
import Tablet.FinitePointLineAvoidance
import Tablet.SingleVertexPolygonalScreening
import Tablet.FinalVertexPolygonalScreening
import Tablet.ScreenedVertexListPolygonalPath
import Tablet.LocalSubdivisionWindowControl

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalPerturbation]
lemma FinitePolygonalPerturbation (K : FinitePolygonalSet)
    (U : Set (EuclideanSpace ℝ (Fin 2))) (γ : PolygonalPath)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (δ : ℝ) :
    IsOpen U →
      γ.carrier ⊆ U →
        γ.source ∈ U \ K.carrier →
          γ.target ∈ U \ K.carrier →
            0 < δ →
              IsCompact A →
                A ⊆ Uᶜ →
                  ∃ γ' : PolygonalPath,
                    γ'.source = γ.source ∧
                      γ'.target = γ.target ∧
                        γ'.carrier ⊆ U ∧
                          γ'.carrier ⊆
                            {p : EuclideanSpace ℝ (Fin 2) |
                              ∃ q : EuclideanSpace ℝ (Fin 2), q ∈ γ.carrier ∧ dist p q < δ} ∧
                            PolygonalPathInGeneralPosition γ' K ∧
                              Disjoint γ'.carrier A := by
-- BODY
  intro hU hγU hsource htarget hδ hA hAU
  by_cases hsame : γ.source = γ.target
  · obtain ⟨γ', hγ'source, hγ'target, hγ'carrier, hγ'gp⟩ :=
      SingletonPathInGeneralPosition K γ.source hsource.2
    refine ⟨γ', hγ'source, ?_, ?_, ?_, hγ'gp, ?_⟩
    · rw [hγ'target, hsame]
    · rw [hγ'carrier]
      intro p hp
      simp only [Set.mem_singleton_iff] at hp
      exact hp ▸ hsource.1
    · rw [hγ'carrier]
      intro p hp
      simp only [Set.mem_singleton_iff] at hp
      subst p
      refine ⟨γ.source, ?_, ?_⟩
      · rw [γ.carrier_eq]
        left
        simp
      · simpa using hδ
    · rw [hγ'carrier]
      rw [Set.disjoint_left]
      intro p hp hpA
      simp only [Set.mem_singleton_iff] at hp
      have hpU : p ∈ U := hp ▸ hsource.1
      exact hAU hpA hpU
  · let E := EuclideanSpace ℝ (Fin 2)
    let vertexCarrier : List E → Set E := fun xs =>
      ({γ.source, γ.target} : Set E) ∪
        {p : E | ∃ i : ℕ, ∃ hi : i + 1 < xs.length,
          p ∈ segment ℝ xs[i] xs[i + 1]}
    let near : Set E :=
      {p : E | ∃ q : E, q ∈ γ.carrier ∧ dist p q < δ}
    have hlocal_screened :
        ∃ xs : List E,
          xs ≠ [] ∧
            xs.head? = some γ.source ∧
              xs.getLast? = some γ.target ∧
                (∀ v : E, v ∈ xs → v ∉ K.carrier) ∧
                  (∀ (i : ℕ) (hi : i + 1 < xs.length)
                      (p : E), p ∈ K.points → p ∉ segment ℝ xs[i] xs[i + 1]) ∧
                    (∀ (i : ℕ) (hi : i + 1 < xs.length)
                        (s : E × E), s ∈ K.segments →
                          ¬ ∃ p q : E, p ≠ q ∧
                            segment ℝ p q ⊆
                              segment ℝ xs[i] xs[i + 1] ∩ segment ℝ s.1 s.2) ∧
                      (∀ (i : ℕ) (hi : i + 1 < xs.length)
                          (s : E × E) (_hs : s ∈ K.segments) (p : E),
                          p ∈ openSegment ℝ xs[i] xs[i + 1] →
                            p ∈ openSegment ℝ s.1 s.2 →
                              ¬ ∃ c : ℝ,
                                s.2 - s.1 = c • (xs[i + 1] - xs[i])) ∧
                        vertexCarrier xs ⊆ U ∧
                          vertexCarrier xs ⊆ near := by
      -- This is the paper's local subdivision/window step, followed by the
      -- finite screening induction inside those windows.  The previous
      -- global-U four-vertex construction did not provide these controls.
      obtain ⟨ρ, hρpos, hwindowControl⟩ :=
        LocalSubdivisionWindowControl U γ δ hU hγU hδ
      sorry
    obtain ⟨xs, hxs_nonempty, hxs_head, hxs_last, hvertices, hpoints, hoverlap,
        htransverse, hxsU, hxsNear⟩ := hlocal_screened
    obtain ⟨γ', _hvertices, hγ'source, hγ'target, _hcarrier, hγ'gp⟩ :=
      ScreenedVertexListPolygonalPath K xs γ.source γ.target hxs_nonempty hxs_head hxs_last
        hsource.2 htarget.2 hvertices hpoints hoverlap htransverse
    have hγ'U : γ'.carrier ⊆ U := by
      rw [_hcarrier]
      simpa [vertexCarrier] using hxsU
    have hγ'near : γ'.carrier ⊆
        {p : EuclideanSpace ℝ (Fin 2) |
          ∃ q : EuclideanSpace ℝ (Fin 2), q ∈ γ.carrier ∧ dist p q < δ} := by
      rw [_hcarrier]
      simpa [vertexCarrier, near] using hxsNear
    refine ⟨γ', hγ'source, hγ'target, hγ'U, hγ'near, hγ'gp, ?_⟩
    rw [Set.disjoint_left]
    intro p hpγ hpA
    exact hAU hpA (hγ'U hpγ)
