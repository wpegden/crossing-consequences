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
  · sorry
