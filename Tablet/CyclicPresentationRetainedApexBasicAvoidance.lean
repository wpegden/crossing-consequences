import Tablet.CyclicPresentationRetainedSideFanBridge
import Tablet.FinitePointLineAvoidance

open Classical
noncomputable section

set_option maxHeartbeats 800000

-- [TABLET NODE: CyclicPresentationRetainedApexBasicAvoidance]
lemma CyclicPresentationRetainedApexBasicAvoidance
    (γ : PolygonalPath) {J : SimpleClosedPolygonalCurve} {K : FinitePolygonalSet}
    (R : CyclicCurvePresentation J K) :
    let retained : Finset ℕ :=
      ((Finset.range γ.vertices.length).filter fun i =>
        if hi : i + 1 < γ.vertices.length then
          γ.vertices[i] ≠ γ.vertices[i + 1]
        else
          False)
    let start : retained → EuclideanSpace ℝ (Fin 2) := fun i =>
      γ.vertices[i.1]'(by
        have h := i.2
        simp [retained] at h
        exact h.1)
    let stop : retained → EuclideanSpace ℝ (Fin 2) := fun i =>
      γ.vertices[i.1 + 1]'(by
        have h := i.2
        simp [retained] at h
        exact h.2.choose)
    ∀ (σ : Equiv.Perm retained),
      (∀ i : retained, start (σ i) = stop i) →
        ∃ z : EuclideanSpace ℝ (Fin 2),
          z ∉ J.carrier ∧
            (∀ i : retained, z ≠ start i) ∧
              (∀ i : retained, start (σ i) ≠ z) ∧
                (∀ i : retained, start i ≠ start (σ i)) ∧
                  (∀ i : retained,
                    ¬ ∃ c : ℝ, start (σ i) - start i = c • (z - start i)) := by
-- BODY
  intro retained start stop σ hσ
  let E := EuclideanSpace ℝ (Fin 2)
  have line_dim_test :
      ∀ (u v : E), u ≠ v →
        ((affineSpan ℝ ({u, v} : Set E) : Set E).Nonempty ∧
          Module.finrank ℝ (affineSpan ℝ ({u, v} : Set E)).direction = 1) := by
    intro u v huv
    constructor
    · exact ⟨u, left_mem_affineSpan_pair ℝ u v⟩
    · rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (sub_ne_zero.mpr huv)
  have segment_subset_line :
      ∀ (u v : E), segment ℝ u v ⊆ (affineSpan ℝ ({u, v} : Set E) : Set E) := by
    intro u v x hx
    rw [segment_eq_image_lineMap] at hx
    rcases hx with ⟨t, _ht, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t u v
  have smul_parallel_mem_line :
      ∀ {a x b : E}, (∃ c : ℝ, b - a = c • (x - a)) → a ≠ b →
        x ∈ (affineSpan ℝ ({a, b} : Set E) : Set E) := by
    intro a x b hc hab
    rcases hc with ⟨c, hc⟩
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hzero : b - a = 0 := by simpa [hc0] using hc
      exact hab ((sub_eq_zero.mp hzero).symm)
    have hx_sub : x - a = c⁻¹ • (b - a) := by
      calc
        x - a = c⁻¹ • (c • (x - a)) := by simp [hc_ne]
        _ = c⁻¹ • (b - a) := by rw [hc]
    have hx_eq : x = a + c⁻¹ • (b - a) := by
      calc
        x = a + (x - a) := by abel
        _ = a + c⁻¹ • (b - a) := by rw [hx_sub]
    rw [hx_eq]
    have h := smul_vsub_vadd_mem_affineSpan_pair (k := ℝ)
      (p₁ := a) (p₂ := b) (c⁻¹)
    simpa [vsub_eq_sub, add_comm, add_left_comm, add_assoc] using h
  have hside : ∀ i : retained, start i ≠ start (σ i) := by
    intro i hbad
    have hi := i.2
    simp [retained] at hi
    rcases hi.2 with ⟨_hi_succ, hne⟩
    have hstart_stop : start i ≠ stop i := by
      simpa [start, stop] using hne
    exact hstart_stop (hbad.trans (hσ i))
  let supportLine : {p : E // p ∈ R.vertices} → AffineSubspace ℝ E := fun p =>
    affineSpan ℝ ({p.1, (R.successor p).1} : Set E)
  let sideLine : retained → AffineSubspace ℝ E := fun i =>
    affineSpan ℝ ({start i, start (σ i)} : Set E)
  let apexPoints : Finset E := Finset.univ.image start
  let lines : Finset (AffineSubspace ℝ E) :=
    (R.vertices.attach.image supportLine) ∪ (Finset.univ.image sideLine)
  have hline : ∀ ℓ ∈ lines, (ℓ : Set E).Nonempty ∧ Module.finrank ℝ ℓ.direction = 1 := by
    intro ℓ hℓ
    simp only [lines, Finset.mem_union, Finset.mem_image] at hℓ
    rcases hℓ with hsupport | hsideLine
    · rcases hsupport with ⟨p, _hp, rfl⟩
      exact line_dim_test p.1 (R.successor p).1 (R.successor_nondegenerate p)
    · rcases hsideLine with ⟨i, _hi, rfl⟩
      exact line_dim_test (start i) (start (σ i)) (hside i)
  have hWnonempty : (Set.univ : Set E).Nonempty := ⟨0, trivial⟩
  obtain ⟨z, _hzW, hzpoints, hzlines⟩ :=
    FinitePointLineAvoidance (Set.univ : Set E) apexPoints lines isOpen_univ hWnonempty hline
  have hzJ : z ∉ J.carrier := by
    intro hzJ
    rw [R.cyclic_carrier_eq] at hzJ
    simp only [Set.mem_iUnion] at hzJ
    rcases hzJ with ⟨p, hzseg⟩
    have hz_support : z ∈ (supportLine p : Set E) :=
      segment_subset_line p.1 (R.successor p).1 hzseg
    have hsupport_mem : supportLine p ∈ lines := by
      simp only [lines, Finset.mem_union, Finset.mem_image]
      left
      exact ⟨p, by simp, rfl⟩
    exact hzlines (supportLine p) hsupport_mem hz_support
  have hza : ∀ i : retained, z ≠ start i := by
    intro i hzi
    apply hzpoints
    change z ∈ (apexPoints : Set E)
    rw [hzi]
    exact Finset.mem_image.mpr ⟨i, by simp, rfl⟩
  have hbz : ∀ i : retained, start (σ i) ≠ z := by
    intro i h
    exact (hza (σ i)) h.symm
  have hncol :
      ∀ i : retained, ¬ ∃ c : ℝ, start (σ i) - start i = c • (z - start i) := by
    intro i hparallel
    have hz_side : z ∈ (sideLine i : Set E) :=
      smul_parallel_mem_line hparallel (hside i)
    have hside_mem : sideLine i ∈ lines := by
      simp only [lines, Finset.mem_union, Finset.mem_image]
      right
      exact ⟨i, by simp, rfl⟩
    exact hzlines (sideLine i) hside_mem hz_side
  exact ⟨z, hzJ, hza, hbz, hside, hncol⟩
