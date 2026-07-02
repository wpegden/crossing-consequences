import Tablet.UnitCircleCyclicAngleData
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Sort

open Classical
open scoped Fin.NatCast
noncomputable section

-- [TABLET NODE: UnitCircleCyclicAngleBasicOrder]
lemma UnitCircleCyclicAngleBasicOrder
    (p : EuclideanSpace ℝ (Fin 2))
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (θ : {x : EuclideanSpace ℝ (Fin 2) // x ∈ S} → ℝ)
    (hθ_mem : ∀ x, 0 ≤ θ x ∧ θ x < 2 * Real.pi)
    (hθ_point : ∀ x,
      x.1 =
        p + WithLp.toLp 2
          (fun i : Fin 2 =>
            if i = 0 then Real.cos (θ x) else Real.sin (θ x)))
    (hθ_inj : Function.Injective θ)
    (hcard : 3 ≤ S.card) :
    ∃ (succ :
        {x : EuclideanSpace ℝ (Fin 2) // x ∈ S} →
          {x : EuclideanSpace ℝ (Fin 2) // x ∈ S})
      (startAngle endAngle :
        {x : EuclideanSpace ℝ (Fin 2) // x ∈ S} → ℝ),
      Function.Bijective succ ∧
      (∀ x, x.1 ≠ (succ x).1) ∧
      (∀ x y,
        (Sym2.mk x.1 (succ x).1 :
            Sym2 (EuclideanSpace ℝ (Fin 2))) =
          Sym2.mk y.1 (succ y).1 →
        x = y) ∧
      (∀ x, 0 ≤ startAngle x ∧ startAngle x < 2 * Real.pi) ∧
      (∀ x,
        x.1 =
          p + WithLp.toLp 2
            (fun i : Fin 2 =>
              if i = 0 then Real.cos (startAngle x) else
                Real.sin (startAngle x))) ∧
      (∀ x,
        (succ x).1 =
          p + WithLp.toLp 2
            (fun i : Fin 2 =>
              if i = 0 then Real.cos (endAngle x) else
                Real.sin (endAngle x))) ∧
      (∀ x, endAngle x = startAngle (succ x) ∨
        endAngle x = startAngle (succ x) + 2 * Real.pi) ∧
      (∀ x, startAngle x < endAngle x) ∧
      (∀ x, endAngle x < startAngle x + 2 * Real.pi) := by
-- BODY
  let A := {x : EuclideanSpace ℝ (Fin 2) // x ∈ S}
  let n := Fintype.card A
  have hnS : n = S.card := by
    simp [n, A]
  have hn3 : 3 ≤ n := by
    simpa [hnS] using hcard
  have hnpos : 0 < n := by omega
  haveI : NeZero n := ⟨Nat.ne_of_gt hnpos⟩
  letI : LinearOrder A := LinearOrder.lift' θ hθ_inj
  let e : Fin n ≃o A := Fintype.orderIsoFinOfCardEq A rfl
  let shift : Equiv.Perm (Fin n) :=
    { toFun := fun i => i + 1
      invFun := fun i => i - 1
      left_inv := by
        intro i
        simp
      right_inv := by
        intro i
        simp }
  let succ : A → A := fun x => e (shift (e.symm x))
  let startAngle : A → ℝ := θ
  let endAngle : A → ℝ :=
    fun x => if shift (e.symm x) = 0 then θ (succ x) + 2 * Real.pi else θ (succ x)
  have hθ_strict : StrictMono (fun i : Fin n => θ (e i)) := by
    intro i j hij
    change θ (e i) < θ (e j)
    exact e.strictMono hij
  have hshift_apply : ∀ i : Fin n, shift i = i + 1 := by
    intro i
    rfl
  have hshift_ne_self : ∀ i : Fin n, shift i ≠ i := by
    intro i h
    have hone_zero : (1 : Fin n) = 0 := by
      apply add_left_cancel (a := i)
      calc
        i + 1 = i := by simpa [hshift_apply] using h
        _ = i + 0 := by simp
    have hdiv : n ∣ 1 := by
      simpa using (Fin.natCast_eq_zero (a := 1) (n := n)).mp hone_zero
    have hle : n ≤ 1 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have hshift2_ne_self : ∀ i : Fin n, shift (shift i) ≠ i := by
    intro i h
    have htwo_zero : (2 : Fin n) = 0 := by
      apply add_left_cancel (a := i)
      calc
        i + (2 : Fin n) = i + 1 + 1 := by norm_num [hshift_apply, add_assoc]
        _ = i := by simpa [hshift_apply] using h
        _ = i + 0 := by simp
    have hdiv : n ∣ 2 := by
      simpa using (Fin.natCast_eq_zero (a := 2) (n := n)).mp htwo_zero
    have hle : n ≤ 2 := Nat.le_of_dvd (by norm_num) hdiv
    omega
  have hshift_lt_of_ne_zero : ∀ i : Fin n, shift i ≠ 0 → i < shift i := by
    intro i hne
    have hne' : i + 1 ≠ 0 := by simpa [hshift_apply] using hne
    have hlt : i.val + 1 < n := by
      by_contra hnot
      have hle : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
      have heq : i.val + 1 = n := le_antisymm hle (le_of_not_gt hnot)
      have hzero : i + 1 = 0 := by
        have hone : ((1 : Fin n) : ℕ) = 1 := by
          change 1 % n = 1
          exact Nat.mod_eq_of_lt (by omega)
        ext
        rw [Fin.val_add_eq_ite]
        rw [hone, heq]
        simp
      exact hne' hzero
    simp [hshift_apply, Fin.lt_def, Fin.val_add_one_of_lt' hlt]
  have hsucc_bijective : Function.Bijective succ := by
    constructor
    · intro x y hxy
      dsimp [succ] at hxy
      have h1 := e.injective hxy
      have h2 := shift.injective h1
      exact e.symm.injective h2
    · intro y
      exact ⟨e (shift.symm (e.symm y)), by simp [succ]⟩
  have hsucc_ne : ∀ x : A, x.1 ≠ (succ x).1 := by
    intro x hx
    have hxs : succ x = x := Subtype.ext hx.symm
    have hidx : shift (e.symm x) = e.symm x := by
      exact e.injective (by simpa [succ] using hxs)
    exact hshift_ne_self (e.symm x) hidx
  have hendpoint_unique :
      ∀ x y : A,
        (Sym2.mk x.1 (succ x).1 :
            Sym2 (EuclideanSpace ℝ (Fin 2))) =
          Sym2.mk y.1 (succ y).1 →
        x = y := by
    intro x y hxy
    rcases (Sym2.eq_iff).mp hxy with hdir | hswap
    · exact Subtype.ext hdir.1
    · have hx_succy : x = succ y := Subtype.ext hswap.1
      have hsuccx_y : succ x = y := Subtype.ext hswap.2
      have hidx1 : e.symm x = shift (e.symm y) := by
        simpa [succ] using congrArg e.symm hx_succy
      have hidx2 : shift (e.symm x) = e.symm y := by
        simpa [succ] using congrArg e.symm hsuccx_y
      have hperiod : shift (shift (e.symm y)) = e.symm y := by
        simpa [hidx1] using hidx2
      exact False.elim (hshift2_ne_self (e.symm y) hperiod)
  have hend_point : ∀ x : A,
      (succ x).1 =
        p + WithLp.toLp 2
          (fun i : Fin 2 =>
            if i = 0 then Real.cos (endAngle x) else Real.sin (endAngle x)) := by
    intro x
    by_cases hwrap : shift (e.symm x) = 0
    · simpa [endAngle, hwrap, Real.cos_add_two_pi, Real.sin_add_two_pi]
        using hθ_point (succ x)
    · simpa [endAngle, hwrap] using hθ_point (succ x)
  have hend_lift : ∀ x : A,
      endAngle x = startAngle (succ x) ∨
        endAngle x = startAngle (succ x) + 2 * Real.pi := by
    intro x
    by_cases hwrap : shift (e.symm x) = 0
    · exact Or.inr (by simp [endAngle, startAngle, hwrap])
    · exact Or.inl (by simp [endAngle, startAngle, hwrap])
  have hgap_pos : ∀ x : A, startAngle x < endAngle x := by
    intro x
    by_cases hwrap : shift (e.symm x) = 0
    · have hidx_ne_zero : e.symm x ≠ 0 := by
        intro hzero
        have : shift (e.symm x) = 1 := by simp [hshift_apply, hzero]
        have h10 : (1 : Fin n) = 0 := by simpa [this] using hwrap
        have hdiv : n ∣ 1 := by
          simpa using (Fin.natCast_eq_zero (a := 1) (n := n)).mp h10
        have hle : n ≤ 1 := Nat.le_of_dvd (by norm_num) hdiv
        omega
      have hzero_lt : (0 : Fin n) < e.symm x :=
        lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hidx_ne_zero)
      have hθlt : θ (e 0) < θ (e (e.symm x)) := hθ_strict hzero_lt
      have hθlt' : θ (succ x) < θ x := by
        simpa [succ, hwrap] using hθlt
      have hxmem := hθ_mem x
      have hsuccmem := hθ_mem (succ x)
      simp [startAngle, endAngle, hwrap]
      linarith [hxmem.2, hsuccmem.1]
    · have hi_lt : e.symm x < shift (e.symm x) :=
        hshift_lt_of_ne_zero (e.symm x) hwrap
      have hθlt : θ (e (e.symm x)) < θ (e (shift (e.symm x))) :=
        hθ_strict hi_lt
      simpa [startAngle, endAngle, succ, hwrap] using hθlt
  have hgap_short : ∀ x : A, endAngle x < startAngle x + 2 * Real.pi := by
    intro x
    by_cases hwrap : shift (e.symm x) = 0
    · have hidx_ne_zero : e.symm x ≠ 0 := by
        intro hzero
        have : shift (e.symm x) = 1 := by simp [hshift_apply, hzero]
        have h10 : (1 : Fin n) = 0 := by simpa [this] using hwrap
        have hdiv : n ∣ 1 := by
          simpa using (Fin.natCast_eq_zero (a := 1) (n := n)).mp h10
        have hle : n ≤ 1 := Nat.le_of_dvd (by norm_num) hdiv
        omega
      have hzero_lt : (0 : Fin n) < e.symm x :=
        lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hidx_ne_zero)
      have hθlt : θ (e 0) < θ (e (e.symm x)) := hθ_strict hzero_lt
      have hθlt' : θ (succ x) < θ x := by
        simpa [succ, hwrap] using hθlt
      simp [startAngle, endAngle, hwrap]
      linarith
    · have hmem_start := hθ_mem x
      have hmem_end := hθ_mem (succ x)
      simp [startAngle, endAngle, hwrap]
      linarith
  exact ⟨succ, startAngle, endAngle, hsucc_bijective, hsucc_ne, hendpoint_unique,
    hθ_mem, hθ_point, hend_point, hend_lift, hgap_pos, hgap_short⟩
