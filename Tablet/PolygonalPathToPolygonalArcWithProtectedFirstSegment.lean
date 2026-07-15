import Tablet.PolygonalPathToPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathToPolygonalArcWithProtectedFirstSegment]
lemma PolygonalPathToPolygonalArcWithProtectedFirstSegment
    (γ : PolygonalPath)
    (U V : Set (EuclideanSpace ℝ (Fin 2)))
    (s a : EuclideanSpace ℝ (Fin 2)) :
    γ.source = s →
      γ.source ≠ γ.target →
        γ.carrier ⊆ U ∪ ({s} : Set (EuclideanSpace ℝ (Fin 2))) →
          s ∉ U →
            (hγlen : 2 ≤ γ.vertices.length) →
              (∀ j : ℕ, (hj : j + 1 < γ.vertices.length) → j ≠ 0 →
                segment ℝ γ.vertices[j] γ.vertices[j + 1] ⊆ U) →
                γ.vertices[0]'(by omega) = s →
                  γ.vertices[1]'(by omega) = a →
                    segment ℝ s a ⊆
                      V ∪ ({s} : Set (EuclideanSpace ℝ (Fin 2))) →
                      openSegment ℝ s a ⊆ V →
      ∃ Γ : PolygonalArc,
        Γ.source = s ∧
          Γ.target = γ.target ∧
            Γ.carrier ⊆ γ.carrier ∧
              Γ.carrier ⊆ U ∪ ({s} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                Γ.relativeInterior ⊆ U ∧
                ∃ hfirst : 0 + 1 < Γ.vertices.length,
                  segment ℝ Γ.vertices[0] Γ.vertices[1] ⊆
                      V ∪ ({s} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                    openSegment ℝ Γ.vertices[0] Γ.vertices[1] ⊆ V := by
-- BODY
  intro hγsource hsource_target hγcarrier hsU hγlen hrest hγzero hγone
    hprotected hprotectedOpen
  obtain ⟨Γ, hΓsource, hΓtarget, hΓcarrier, hlocal⟩ :=
    PolygonalPathToPolygonalArc γ hsource_target
  have hΓsourceS : Γ.source = s := hΓsource.trans hγsource
  have hfirst : 0 + 1 < Γ.vertices.length := by
    exact Γ.length_ge_two
  have hΓzero : Γ.vertices[0] = s := by
    have hhead := Γ.source_eq_head
    rw [List.head?_eq_getElem?] at hhead
    rw [List.getElem?_eq_getElem (by omega)] at hhead
    exact (Option.some.inj hhead).trans hΓsourceS
  have hfirst_ne : Γ.vertices[0] ≠ Γ.vertices[1] := by
    intro heq
    have hidx : (0 : ℕ) = 1 :=
      (Γ.simple_vertices.getElem_inj_iff
        (i := 0) (j := 1) (hi := by omega) (hj := by omega)).1 heq
    omega
  rcases hlocal 0 hfirst with ⟨j, hj, hrefines⟩
  have hjzero : j = 0 := by
    by_contra hjne
    have hsΓ :
        s ∈ segment ℝ Γ.vertices[0] Γ.vertices[1] := by
      rw [← hΓzero]
      exact left_mem_segment ℝ Γ.vertices[0] Γ.vertices[1]
    have hsγ : s ∈ segment ℝ γ.vertices[j] γ.vertices[j + 1] :=
      hrefines hsΓ
    exact hsU (hrest j hj hjne hsγ)
  have hfirstProtected :
      segment ℝ Γ.vertices[0] Γ.vertices[1] ⊆
        V ∪ ({s} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro p hp
    apply hprotected
    simpa [hjzero, hγzero, hγone] using hrefines hp
  have hfirstProtectedOpen :
      openSegment ℝ Γ.vertices[0] Γ.vertices[1] ⊆ V := by
    intro p hp
    have hpProtected := hfirstProtected
      (openSegment_subset_segment ℝ Γ.vertices[0] Γ.vertices[1] hp)
    rcases hpProtected with hpV | hps
    · exact hpV
    · have hps_eq : p = s := by simpa using hps
      have hleft :
          Γ.vertices[0] ∈ openSegment ℝ Γ.vertices[0] Γ.vertices[1] := by
        simpa [hΓzero, hps_eq] using hp
      exact False.elim
        (hfirst_ne
          ((left_mem_openSegment_iff (𝕜 := ℝ)
            (x := Γ.vertices[0]) (y := Γ.vertices[1])).1 hleft))
  refine ⟨Γ, hΓsourceS, hΓtarget, hΓcarrier, ?_, ?_, hfirst, hfirstProtected,
    hfirstProtectedOpen⟩
  · exact fun p hp => hγcarrier (hΓcarrier hp)
  · intro p hp
    rw [Γ.relativeInterior_eq] at hp
    have hpUnion := hγcarrier (hΓcarrier hp.1)
    rcases hpUnion with hpU | hps
    · exact hpU
    · have hps_eq : p = s := by simpa using hps
      exact False.elim (hp.2 (Or.inl (hps_eq.trans hΓsourceS.symm)))
