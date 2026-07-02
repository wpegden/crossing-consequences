import Tablet.PolygonalArc
import Tablet.StraightSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointRectangularWireReplacement]
lemma EndpointRectangularWireReplacement {ι : Type*} [Fintype ι]
    (ε H : ℝ) (L R : ι → EuclideanSpace ℝ (Fin 2))
    (hε : 0 < ε) (hH : 0 < H)
    (hLx : ∀ i, (L i) 0 = -ε)
    (hRx : ∀ i, (R i) 0 = ε)
    (hLy : ∀ i, |(L i) 1| < H)
    (hRy : ∀ i, |(R i) 1| < H)
    (hLinj : Function.Injective L)
    (hRinj : Function.Injective R)
    (horder : ∀ i j, (L i) 1 < (L j) 1 ↔ (R j) 1 < (R i) 1) :
    ∃ M : ι → EuclideanSpace ℝ (Fin 2),
      ∃ Γ : ι → PolygonalArc,
        (Function.Injective M) ∧
          (∀ i, (M i) 0 = 0 ∧ |(M i) 1| < H) ∧
            (∀ i j, (M i) 1 < (M j) 1 ↔ (L i) 1 < (L j) 1) ∧
              (∀ i,
                (Γ i).vertices = [L i, M i, R i] ∧
                  (Γ i).source = L i ∧
                    (Γ i).target = R i ∧
                      (Γ i).carrier ⊆
                        {p : EuclideanSpace ℝ (Fin 2) |
                          -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} ∧
                        (Γ i).relativeInterior ⊆
                          {p : EuclideanSpace ℝ (Fin 2) |
                            -ε < p 0 ∧ p 0 < ε ∧ -H < p 1 ∧ p 1 < H}) ∧
                (∀ ⦃i j : ι⦄,
                  i ≠ j →
                    ¬ ∃ m n : ℕ,
                      ∃ (hm : m + 1 < (Γ i).vertices.length)
                        (hn : n + 1 < (Γ j).vertices.length),
                        ∃ p q : EuclideanSpace ℝ (Fin 2),
                          p ≠ q ∧
                            segment ℝ p q ⊆
                              segment ℝ (Γ i).vertices[m] (Γ i).vertices[m + 1] ∩
                                segment ℝ (Γ j).vertices[n] (Γ j).vertices[n + 1]) ∧
                  (∀ ⦃i j k : ι⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                    i ≠ j → i ≠ k → j ≠ k →
                      p ∈ (Γ i).relativeInterior →
                        p ∈ (Γ j).relativeInterior →
                          p ∈ (Γ k).relativeInterior → False) ∧
                    (∀ ⦃i j : ι⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
                      i ≠ j →
                        p ∈ (Γ i).relativeInterior →
                          p ∈ (Γ j).relativeInterior →
                            ∃ m n : ℕ,
                              ∃ (hm : m + 1 < (Γ i).vertices.length)
                                (hn : n + 1 < (Γ j).vertices.length),
                                p ∈ segment ℝ (Γ i).vertices[m] (Γ i).vertices[m + 1] ∧
                                  p ∈ segment ℝ (Γ j).vertices[n] (Γ j).vertices[n + 1] ∧
                                    ¬ ∃ t : ℝ,
                                      (Γ j).vertices[n + 1] - (Γ j).vertices[n] =
                                        t • ((Γ i).vertices[m + 1] -
                                          (Γ i).vertices[m])) ∧
                      (∀ ⦃i j : ι⦄ ⦃p q : EuclideanSpace ℝ (Fin 2)⦄,
                        i ≠ j →
                          p ∈ (Γ i).relativeInterior →
                            p ∈ (Γ j).relativeInterior →
                              q ∈ (Γ i).relativeInterior →
                                q ∈ (Γ j).relativeInterior →
                                  p = q) := by
-- BODY
  let M : ι → EuclideanSpace ℝ (Fin 2) :=
    fun i => WithLp.toLp 2 (fun k : Fin 2 => if k = 0 then 0 else (L i) 1)
  let Γ : ι → PolygonalArc := fun i =>
    { vertices := [L i, M i, R i]
      length_ge_two := by norm_num
      source := L i
      target := R i
      source_eq_head := by simp
      target_eq_last := by simp
      carrier :=
        {p | ∃ n : ℕ, ∃ hn : n + 1 < [L i, M i, R i].length,
          p ∈ segment ℝ [L i, M i, R i][n] [L i, M i, R i][n + 1]}
      relativeInterior :=
        {p | ∃ n : ℕ, ∃ hn : n + 1 < [L i, M i, R i].length,
          p ∈ segment ℝ [L i, M i, R i][n] [L i, M i, R i][n + 1]} \
          ({L i, R i} : Set (EuclideanSpace ℝ (Fin 2)))
      carrier_eq := by rfl
      relativeInterior_eq := by rfl
      simple_vertices := by
        have hLM : L i ≠ M i := by
          intro h
          have hx : (L i) 0 = (M i) 0 :=
            congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
          have hM0 : (M i) 0 = 0 := by simp [M]
          linarith [hLx i, hM0, hx]
        have hLR : L i ≠ R i := by
          intro h
          have hx : (L i) 0 = (R i) 0 :=
            congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
          linarith [hLx i, hRx i, hx]
        have hMR : M i ≠ R i := by
          intro h
          have hx : (M i) 0 = (R i) 0 :=
            congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
          have hM0 : (M i) 0 = 0 := by simp [M]
          linarith [hRx i, hM0, hx]
        simp [hLM, hLR, hMR]
      segment_intersections := by
        intro m n hm hn hmn
        sorry
      vertices_avoid_nonincident_interiors := by
        intro m n hm hn hnm hnmsucc
        sorry }
  have hM_inj : Function.Injective M := by
    intro i j hij
    apply hLinj
    ext k
    fin_cases k
    · simp [hLx]
    · have hcoord : (M i) 1 = (M j) 1 :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hij
      simpa [M] using hcoord
  have hM_coord : ∀ i, (M i) 0 = 0 ∧ |(M i) 1| < H := by
    intro i
    constructor
    · simp [M]
    · simpa [M] using hLy i
  have hM_order : ∀ i j, (M i) 1 < (M j) 1 ↔ (L i) 1 < (L j) 1 := by
    intro i j
    simp [M]
  have hclosedRect_convex :
      Convex ℝ
        {p : EuclideanSpace ℝ (Fin 2) |
          -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} := by
    convert
      ((convex_Icc (𝕜 := ℝ) (-ε) ε).linear_preimage
          (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 0)).inter
        ((convex_Icc (𝕜 := ℝ) (-H) H).linear_preimage
          (EuclideanSpace.projₗ (𝕜 := ℝ) (ι := Fin 2) 1))
      using 1
    ext p
    simp [Set.preimage, Set.Icc, and_assoc]
  have hΓ_basic :
      ∀ i,
        (Γ i).vertices = [L i, M i, R i] ∧
          (Γ i).source = L i ∧
            (Γ i).target = R i ∧
              (Γ i).carrier ⊆
                {p : EuclideanSpace ℝ (Fin 2) |
                  -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} ∧
                (Γ i).relativeInterior ⊆
                  {p : EuclideanSpace ℝ (Fin 2) |
                    -ε < p 0 ∧ p 0 < ε ∧ -H < p 1 ∧ p 1 < H} := by
    intro i
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · intro p hp
      have hLQ :
          L i ∈
            {p : EuclideanSpace ℝ (Fin 2) |
              -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} := by
        have hy := abs_lt.mp (hLy i)
        simp only [Set.mem_setOf_eq]
        constructor
        · linarith [hLx i]
        constructor
        · linarith [hLx i, hε]
        constructor <;> linarith
      have hMQ :
          M i ∈
            {p : EuclideanSpace ℝ (Fin 2) |
              -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} := by
        have hy := abs_lt.mp (hLy i)
        simp only [Set.mem_setOf_eq]
        constructor
        · simp [M]
          linarith [hε]
        constructor
        · simp [M]
          linarith [hε]
        constructor
        · simp [M]
          linarith
        · simp [M]
          linarith
      have hRQ :
          R i ∈
            {p : EuclideanSpace ℝ (Fin 2) |
              -ε ≤ p 0 ∧ p 0 ≤ ε ∧ -H ≤ p 1 ∧ p 1 ≤ H} := by
        have hy := abs_lt.mp (hRy i)
        simp only [Set.mem_setOf_eq]
        constructor
        · linarith [hRx i, hε]
        constructor
        · linarith [hRx i]
        constructor <;> linarith
      simp [Γ] at hp
      rcases hp with ⟨n, hn, hpseg⟩
      have hn_cases : n = 0 ∨ n = 1 := by
        have hn' : n + 1 < 3 := by simpa using hn
        omega
      rcases hn_cases with rfl | rfl
      · exact hclosedRect_convex.segment_subset hLQ hMQ (by simpa using hpseg)
      · exact hclosedRect_convex.segment_subset hMQ hRQ (by simpa using hpseg)
    · sorry
  refine ⟨M, Γ, hM_inj, hM_coord, hM_order, hΓ_basic, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    sorry
  · intro i j k p hij hik hjk hpi hpj hpk
    sorry
  · intro i j p hij hpi hpj
    sorry
  · intro i j p q hij hpi hpj hqi hqj
    sorry
