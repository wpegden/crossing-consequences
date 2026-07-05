import Tablet.PolygonalPath
import Tablet.FinitePolygonalSet
import Tablet.PolygonalPathInGeneralPosition
import Tablet.SingletonPathInGeneralPosition
import Tablet.FinitePointLineAvoidance
import Tablet.SingleVertexPolygonalScreening
import Tablet.FinalVertexPolygonalScreening
import Tablet.ScreenedVertexListPolygonalPath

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
    obtain ⟨x, hxU, hxK, hxpoints, hxoverlap, hxtransverse⟩ :=
      SingleVertexPolygonalScreening K γ.source U hsource.2 hU ⟨γ.source, hsource.1⟩
    obtain ⟨y, hyU, hyK, hypoints_left, hyoverlap_left, hytransverse_left,
        hypoints_right, hyoverlap_right, hytransverse_right⟩ :=
      FinalVertexPolygonalScreening K x γ.target U hxK htarget.2 hU ⟨x, hxU⟩
    let xs : List E := [γ.source, x, y, γ.target]
    have hxs_nonempty : xs ≠ [] := by
      simp [xs]
    have hxs_head : xs.head? = some γ.source := by
      simp [xs]
    have hxs_last : xs.getLast? = some γ.target := by
      simp [xs]
    have hvertices : ∀ v : E, v ∈ xs → v ∉ K.carrier := by
      intro v hv
      simp [xs] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hsource.2
      · exact hxK
      · exact hyK
      · exact htarget.2
    have hpoints : ∀ (i : ℕ) (hi : i + 1 < xs.length)
        (p : E), p ∈ K.points → p ∉ segment ℝ xs[i] xs[i + 1] := by
      intro i hi p hp
      simp [xs] at hi
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · simpa [xs] using hxpoints p hp
      · simpa [xs] using hypoints_left p hp
      · simpa [xs] using hypoints_right p hp
    have hoverlap : ∀ (i : ℕ) (hi : i + 1 < xs.length)
        (s : E × E), s ∈ K.segments →
          ¬ ∃ p q : E, p ≠ q ∧
            segment ℝ p q ⊆ segment ℝ xs[i] xs[i + 1] ∩ segment ℝ s.1 s.2 := by
      intro i hi s hs
      simp [xs] at hi
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · simpa [xs] using hxoverlap s hs
      · simpa [xs] using hyoverlap_left s hs
      · simpa [xs] using hyoverlap_right s hs
    have htransverse : ∀ (i : ℕ) (hi : i + 1 < xs.length)
        (s : E × E) (_hs : s ∈ K.segments) (p : E),
        p ∈ openSegment ℝ xs[i] xs[i + 1] →
          p ∈ openSegment ℝ s.1 s.2 →
            ¬ ∃ c : ℝ, s.2 - s.1 = c • (xs[i + 1] - xs[i]) := by
      intro i hi s hs p hpseg hps
      simp [xs] at hi
      have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi_cases with rfl | rfl | rfl
      · simpa [xs] using hxtransverse s hs p hpseg hps
      · simpa [xs] using hytransverse_left s hs p hpseg hps
      · simpa [xs] using hytransverse_right s hs p hpseg hps
    obtain ⟨γ', _hvertices, hγ'source, hγ'target, _hcarrier, hγ'gp⟩ :=
      ScreenedVertexListPolygonalPath K xs γ.source γ.target hxs_nonempty hxs_head hxs_last
        hsource.2 htarget.2 hvertices hpoints hoverlap htransverse
    have hγ'U : γ'.carrier ⊆ U := by
      sorry
    have hγ'near : γ'.carrier ⊆
        {p : EuclideanSpace ℝ (Fin 2) |
          ∃ q : EuclideanSpace ℝ (Fin 2), q ∈ γ.carrier ∧ dist p q < δ} := by
      sorry
    refine ⟨γ', hγ'source, hγ'target, hγ'U, hγ'near, hγ'gp, ?_⟩
    rw [Set.disjoint_left]
    intro p hpγ hpA
    exact hAU hpA (hγ'U hpγ)
