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
      have hseg_vertices :
          ∀ (i : ℕ) (hi : i + 1 < γ.vertices.length),
            segment ℝ γ.vertices[i] γ.vertices[i + 1] ⊆ γ.carrier := by
        intro i hi p hp
        rw [γ.carrier_eq]
        right
        exact ⟨i, hi, hp⟩
      have hanchors_exists :
          ∃ anchors : List E,
            anchors.head? = some γ.source ∧
              anchors.getLast? = some γ.target ∧
                3 ≤ anchors.length ∧
                  (∀ (i : ℕ) (hi : i + 1 < anchors.length),
                    segment ℝ anchors[i] anchors[i + 1] ⊆ γ.carrier) := by
        cases hverts : γ.vertices with
        | nil =>
            exact False.elim (γ.vertices_nonempty hverts)
        | cons v vs =>
            cases hvs : vs with
            | nil =>
                have hhead := γ.source_eq_head
                have hlast := γ.target_eq_last
                rw [hverts, hvs] at hhead hlast
                simp at hhead hlast
                exact False.elim (hsame (hhead.symm.trans hlast))
            | cons w ws =>
                cases hws : ws with
                | nil =>
                    let mid : E := ((1 / 2 : ℝ) • γ.source + (1 / 2 : ℝ) • γ.target)
                    refine ⟨[γ.source, mid, γ.target], ?_, ?_, ?_, ?_⟩
                    · simp
                    · simp
                    · simp
                    · intro i hi p hp
                      have hlen_small : i < 2 := by
                        have hi' : i + 1 < 3 := by simpa using hi
                        omega
                      interval_cases i
                      · have hsource_v : v = γ.source := by
                          have hhead := γ.source_eq_head
                          rw [hverts, hvs] at hhead
                          simp at hhead
                          exact hhead
                        have htarget_w : w = γ.target := by
                          have hlast := γ.target_eq_last
                          rw [hverts, hvs, hws] at hlast
                          simp at hlast
                          exact hlast
                        have hseg_st : segment ℝ γ.source γ.target ⊆ γ.carrier := by
                          intro q hq
                          rw [γ.carrier_eq]
                          right
                          refine ⟨0, ?_, ?_⟩
                          · rw [hverts, hvs, hws]
                            simp
                          · simpa [hverts, hvs, hws, hsource_v, htarget_w] using hq
                        apply hseg_st
                        have hmid : mid ∈ segment ℝ γ.source γ.target := by
                          refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, ?_, rfl⟩
                          norm_num
                        exact (convex_segment γ.source γ.target).segment_subset
                          (left_mem_segment ℝ γ.source γ.target) hmid hp
                      · have hsource_v : v = γ.source := by
                          have hhead := γ.source_eq_head
                          rw [hverts, hvs] at hhead
                          simp at hhead
                          exact hhead
                        have htarget_w : w = γ.target := by
                          have hlast := γ.target_eq_last
                          rw [hverts, hvs, hws] at hlast
                          simp at hlast
                          exact hlast
                        have hseg_st : segment ℝ γ.source γ.target ⊆ γ.carrier := by
                          intro q hq
                          rw [γ.carrier_eq]
                          right
                          refine ⟨0, ?_, ?_⟩
                          · rw [hverts, hvs, hws]
                            simp
                          · simpa [hverts, hvs, hws, hsource_v, htarget_w] using hq
                        apply hseg_st
                        have hmid : mid ∈ segment ℝ γ.source γ.target := by
                          refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, ?_, rfl⟩
                          norm_num
                        exact (convex_segment γ.source γ.target).segment_subset hmid
                          (right_mem_segment ℝ γ.source γ.target) hp
                | cons z zs =>
                    refine ⟨γ.vertices, γ.source_eq_head, γ.target_eq_last, ?_, hseg_vertices⟩
                    rw [hverts, hvs, hws]
                    simp
      obtain ⟨anchors, hanchors_head, hanchors_last, hanchors_len, hanchors_segments⟩ :=
        hanchors_exists
      have hfinite_screened :
          ∃ xs : List E,
            xs.length = anchors.length ∧
              xs.head? = some γ.source ∧
                xs.getLast? = some γ.target ∧
                  (∀ (i : ℕ) (hxi : i < xs.length) (hai : i < anchors.length),
                    dist xs[i] anchors[i] < ρ) ∧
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
                                    s.2 - s.1 = c • (xs[i + 1] - xs[i])) := by
        -- Remaining finite induction: choose interior vertices in the
        -- ρ-balls around the anchors, using SingleVertexPolygonalScreening
        -- until the last interior choice and FinalVertexPolygonalScreening
        -- for the final fixed target.
        by_cases hanchors_three : anchors.length = 3
        · have hanchors_shape : ∃ a b c : E, anchors = [a, b, c] := by
            cases anchors with
            | nil =>
                simp at hanchors_three
            | cons a rest =>
                cases rest with
                | nil =>
                    simp at hanchors_three
                | cons b rest' =>
                    cases rest' with
                    | nil =>
                        simp at hanchors_three
                    | cons c rest'' =>
                        cases rest'' with
                        | nil =>
                            exact ⟨a, b, c, rfl⟩
                        | cons d rest''' =>
                            simp at hanchors_three
          rcases hanchors_shape with ⟨a, b, c, rfl⟩
          simp at hanchors_head hanchors_last
          subst a
          subst c
          have hball_nonempty : (Metric.ball b ρ : Set E).Nonempty := by
            refine ⟨b, ?_⟩
            rw [Metric.mem_ball, dist_self]
            exact hρpos
          obtain ⟨x, hxball, hxK, hpoints_left, hoverlap_left, htrans_left,
              hpoints_right, hoverlap_right, htrans_right⟩ :=
            FinalVertexPolygonalScreening K γ.source γ.target (Metric.ball b ρ)
              hsource.2 htarget.2 Metric.isOpen_ball hball_nonempty
          refine ⟨[γ.source, x, γ.target], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp
          · simp
          · simp
          · intro i hxi _hai
            have hi3 : i < 3 := by simpa using hxi
            interval_cases i
            · change dist γ.source γ.source < ρ
              rw [dist_self]
              exact hρpos
            · simpa [Metric.mem_ball] using hxball
            · change dist γ.target γ.target < ρ
              rw [dist_self]
              exact hρpos
          · intro v hv
            simp only [List.mem_cons, List.not_mem_nil] at hv
            rcases hv with rfl | rfl | hvtarget
            · exact hsource.2
            · exact hxK
            · rcases hvtarget with rfl | hvnil
              · exact htarget.2
              · cases hvnil
          · intro i hi p hpK hpseg
            have hi2 : i < 2 := by
              have hi3 : i + 1 < 3 := by simpa using hi
              omega
            interval_cases i
            · exact hpoints_left p hpK (by simpa using hpseg)
            · exact hpoints_right p hpK (by simpa using hpseg)
          · intro i hi s hsK hover
            have hi2 : i < 2 := by
              have hi3 : i + 1 < 3 := by simpa using hi
              omega
            interval_cases i
            · exact hoverlap_left s hsK (by simpa using hover)
            · exact hoverlap_right s hsK (by simpa using hover)
          · intro i hi s hsK p hpopen hpsopen
            have hi2 : i < 2 := by
              have hi3 : i + 1 < 3 := by simpa using hi
              omega
            interval_cases i
            · exact htrans_left s hsK p (by simpa using hpopen) hpsopen
            · exact htrans_right s hsK p (by simpa using hpopen) hpsopen
        · -- Longer anchor lists require the remaining finite induction over
          -- the interior anchor balls.
          sorry
      obtain ⟨xs, hxs_len, hxs_head, hxs_last, hclose, hvertices, hpoints,
          hoverlap, htransverse⟩ := hfinite_screened
      obtain ⟨hxsU, hxsNear⟩ :=
        hwindowControl anchors xs hxs_len hanchors_segments hclose
      have hxs_nonempty : xs ≠ [] := by
        intro hnil
        have hxs_len_zero : xs.length = 0 := by simp [hnil]
        omega
      exact ⟨xs, hxs_nonempty, hxs_head, hxs_last, hvertices, hpoints, hoverlap,
        htransverse, hxsU, hxsNear⟩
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
