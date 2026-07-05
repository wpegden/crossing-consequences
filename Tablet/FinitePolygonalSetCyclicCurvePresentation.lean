import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonalArc
import Tablet.FinitePolygonalSet
import Tablet.CyclicCurvePresentation
import Mathlib.GroupTheory.Perm.Cycle.Concrete

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicCurvePresentation]
lemma FinitePolygonalSetCyclicCurvePresentation
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier) :
    Nonempty (CyclicCurvePresentation J K) := by
-- BODY
  have arc_source_mem_carrier :
      ∀ γ : PolygonalArc, γ.source ∈ γ.carrier := by
    intro γ
    rw [γ.carrier_eq]
    refine ⟨0, ?_, ?_⟩
    · have hlen : 2 ≤ γ.vertices.length := γ.length_ge_two
      omega
    · have h0 : 0 < γ.vertices.length := by
        have hlen : 2 ≤ γ.vertices.length := γ.length_ge_two
        omega
      have hsource : γ.vertices[0] = γ.source := by
        have hget : γ.vertices[0]? = some γ.vertices[0] :=
          List.getElem?_eq_getElem h0
        rw [← List.head?_eq_getElem?, γ.source_eq_head] at hget
        exact Option.some.inj hget.symm
      have h1 : 1 < γ.vertices.length := by
        have hlen : 2 ≤ γ.vertices.length := γ.length_ge_two
        omega
      simpa [hsource] using left_mem_segment ℝ γ.source γ.vertices[1]
  have simple_closed_carrier_nontrivial :
      ∃ p q : EuclideanSpace ℝ (Fin 2),
        p ∈ J.carrier ∧ q ∈ J.carrier ∧ p ≠ q := by
    rcases J.edgeArcs_nonempty with ⟨γ, hγ⟩
    have h0lt : 0 < γ.vertices.length := by
      have hlen : 2 ≤ γ.vertices.length := γ.length_ge_two
      omega
    have h1lt : 1 < γ.vertices.length := by
      have hlen : 2 ≤ γ.vertices.length := γ.length_ge_two
      omega
    have hsource : γ.vertices[0] = γ.source := by
      have hget : γ.vertices[0]? = some γ.vertices[0] :=
        List.getElem?_eq_getElem h0lt
      rw [← List.head?_eq_getElem?, γ.source_eq_head] at hget
      exact Option.some.inj hget.symm
    have hne01 : γ.source ≠ γ.vertices[1] := by
      intro hEq
      have hgetEq : γ.vertices[0] = γ.vertices[1] := by
        simpa [hsource] using hEq
      have hidx : (0 : ℕ) = 1 := by
        exact (γ.simple_vertices.getElem_inj_iff).mp hgetEq
      omega
    have hsrcJ : γ.source ∈ J.carrier := by
      rw [J.carrier_eq]
      exact Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, arc_source_mem_carrier γ⟩
    have h1arc : γ.vertices[1] ∈ γ.carrier := by
      rw [γ.carrier_eq]
      refine ⟨0, ?_, ?_⟩
      · omega
      · simpa [hsource] using right_mem_segment ℝ γ.source γ.vertices[1]
    have h1J : γ.vertices[1] ∈ J.carrier := by
      rw [J.carrier_eq]
      exact Set.mem_iUnion.2 ⟨⟨γ, hγ⟩, h1arc⟩
    exact ⟨γ.source, γ.vertices[1], hsrcJ, h1J, hne01⟩
  have points_card_two_le : 2 ≤ K.points.card := by
    by_contra hlt
    have hcard_le : K.points.card ≤ 1 := by omega
    have hsegments_empty : K.segments = ∅ := by
      ext s
      constructor
      · intro hs
        rcases K.segment_endpoints_listed s hs with ⟨hs1, hs2⟩
        have h_eq : s.1 = s.2 := by
          by_contra hne
          have hpair :
              ({s.1, s.2} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ K.points := by
            intro x hx
            simp at hx
            rcases hx with rfl | rfl
            · exact hs1
            · exact hs2
          have htwo : 2 ≤ K.points.card := by
            calc
              2 = ({s.1, s.2} : Finset (EuclideanSpace ℝ (Fin 2))).card := by
                simp [hne]
              _ ≤ K.points.card := Finset.card_le_card hpair
          omega
        exact (K.segment_nondegenerate s hs h_eq).elim
      · simp
    have hK_subset_points :
        K.carrier ⊆ (K.points : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro p hp
      rw [K.carrier_eq] at hp
      rcases hp with hp_points | hp_seg
      · exact hp_points
      · simp [hsegments_empty] at hp_seg
    rcases simple_closed_carrier_nontrivial with ⟨p, q, hpJ, hqJ, hpq⟩
    have hpK : p ∈ K.points := hK_subset_points (by rwa [hKJ])
    have hqK : q ∈ K.points := hK_subset_points (by rwa [hKJ])
    have hpair :
        ({p, q} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ K.points := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hpK
      · exact hqK
    have htwo : 2 ≤ K.points.card := by
      calc
        2 = ({p, q} : Finset (EuclideanSpace ℝ (Fin 2))).card := by
          simp [hpq]
        _ ≤ K.points.card := Finset.card_le_card hpair
    omega
  have hpoints_nonempty : K.points.Nonempty := by
    exact Finset.card_pos.mp (by omega)
  let L : List {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points} := K.points.attach.toList
  have hlen : 2 ≤ L.length := by
    simpa [L] using points_card_two_le
  have hnodup : L.Nodup := by
    simpa [L] using K.points.attach.nodup_toList
  let σ : Equiv.Perm {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points} := L.formPerm
  have hcycle : Equiv.Perm.IsCycle σ := by
    simpa [σ] using List.isCycle_formPerm hnodup hlen
  refine ⟨⟨K.points, hKJ, ?_, hpoints_nonempty, ?_, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rfl
  · intro p hp
    rw [← hKJ, K.carrier_eq]
    exact Or.inl hp
  · intro p q
    have hp_ne : σ p ≠ p := by
      have hp_mem : p ∈ L := by
        simp [L]
      exact (List.formPerm_apply_mem_ne_self_iff _ hnodup _ hp_mem).mpr hlen
    have hq_ne : σ q ≠ q := by
      have hq_mem : q ∈ L := by
        simp [L]
      exact (List.formPerm_apply_mem_ne_self_iff _ hnodup _ hq_mem).mpr hlen
    rcases hcycle.exists_pow_eq hp_ne hq_ne with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    change ((⇑σ)^[n]) p = q
    rw [Equiv.Perm.iterate_eq_pow σ n]
    exact hn
  · intro p hp_eq
    have hp_fixed : σ p = p := Subtype.ext hp_eq.symm
    have hp_mem : p ∈ L := by
      simp [L]
    have hp_ne : σ p ≠ p :=
      (List.formPerm_apply_mem_ne_self_iff _ hnodup _ hp_mem).mpr hlen
    exact hp_ne hp_fixed
  · sorry
  · sorry
  · sorry
  · sorry
  · intro s t hs ht hst p hps hpt
    exact K.segment_intersections_listed s t hs ht hst p hps hpt
