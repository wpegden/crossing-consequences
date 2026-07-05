import Tablet.FinitePolygonalSetCyclicTraversalCuts

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicSameArcSeparatedSegmentPiecesDisjoint]
lemma FinitePolygonalSetCyclicSameArcSeparatedSegmentPiecesDisjoint
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (D : FinitePolygonalSetCyclicTraversalCuts J K)
    (p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points})
    (m n : ℕ)
    (hm : m < (D.arcPieceOrder p).length)
    (hn : n < (D.arcPieceOrder p).length)
    (hsame :
      D.pieceArc ((D.arcPieceOrder p)[m]'hm) =
        D.pieceArc ((D.arcPieceOrder p)[n]'hn))
    (hgap :
      (D.pieceSegmentIndex ((D.arcPieceOrder p)[m]'hm)).1 + 1 <
        (D.pieceSegmentIndex ((D.arcPieceOrder p)[n]'hn)).1) :
    Disjoint
      (D.pieceCarrier ((D.arcPieceOrder p)[m]'hm))
      (D.pieceCarrier ((D.arcPieceOrder p)[n]'hn)) := by
-- BODY
  let i : D.pieceIndex := (D.arcPieceOrder p)[m]'hm
  let j : D.pieceIndex := (D.arcPieceOrder p)[n]'hn
  let γ : PolygonalArc := (D.pieceArc i).1
  let a : ℕ := (D.pieceSegmentIndex i).1
  let b : ℕ := (D.pieceSegmentIndex j).1
  have hi : a + 1 < γ.vertices.length := by
    simpa [γ, a] using (D.pieceSegmentIndex i).2
  have hj : b + 1 < γ.vertices.length := by
    simpa [γ, b, i, j, hsame] using (D.pieceSegmentIndex j).2
  have hpiece_subset_parent :
      ∀ q : D.pieceIndex,
        D.pieceCarrier q ⊆
          segment ℝ
            ((D.pieceArc q).1.vertices[(D.pieceSegmentIndex q).1]'
              (Nat.lt_of_succ_lt (D.pieceSegmentIndex q).2))
            ((D.pieceArc q).1.vertices[(D.pieceSegmentIndex q).1 + 1]'
              (D.pieceSegmentIndex q).2) := by
    intro q x hx
    rw [D.pieceCarrier_eq q] at hx
    have hs :
        D.pieceSource q ∈
          segment ℝ
            ((D.pieceArc q).1.vertices[(D.pieceSegmentIndex q).1]'
              (Nat.lt_of_succ_lt (D.pieceSegmentIndex q).2))
            ((D.pieceArc q).1.vertices[(D.pieceSegmentIndex q).1 + 1]'
              (D.pieceSegmentIndex q).2) := by
      rw [D.pieceSource_eq q, segment_eq_image_lineMap]
      exact ⟨(D.pieceSourceParam q).1, (D.pieceSourceParam q).2, rfl⟩
    have ht :
        D.pieceTarget q ∈
          segment ℝ
            ((D.pieceArc q).1.vertices[(D.pieceSegmentIndex q).1]'
              (Nat.lt_of_succ_lt (D.pieceSegmentIndex q).2))
            ((D.pieceArc q).1.vertices[(D.pieceSegmentIndex q).1 + 1]'
              (D.pieceSegmentIndex q).2) := by
      rw [D.pieceTarget_eq q, segment_eq_image_lineMap]
      exact ⟨(D.pieceTargetParam q).1, (D.pieceTargetParam q).2, rfl⟩
    exact (convex_segment _ _).segment_subset hs ht hx
  have hparent_empty :
      segment ℝ (γ.vertices[a]'(Nat.lt_of_succ_lt hi)) (γ.vertices[a + 1]'hi) ∩
          segment ℝ (γ.vertices[b]'(Nat.lt_of_succ_lt hj)) (γ.vertices[b + 1]'hj) =
        (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hab : a + 1 < b := by
      simpa [a, b, i, j] using hgap
    have hinter := γ.segment_intersections hi hj (by omega)
    have hnot_adj : b ≠ a + 1 := by omega
    simpa [hnot_adj] using hinter
  rw [Set.disjoint_left]
  intro x hxi hxj
  have hxi_parent :
      x ∈ segment ℝ (γ.vertices[a]'(Nat.lt_of_succ_lt hi))
          (γ.vertices[a + 1]'hi) := by
    simpa [γ, a, i] using hpiece_subset_parent i hxi
  have hxj_parent :
      x ∈ segment ℝ (γ.vertices[b]'(Nat.lt_of_succ_lt hj))
          (γ.vertices[b + 1]'hj) := by
    simpa [γ, b, i, j, hsame] using hpiece_subset_parent j hxj
  have hx_inter :
      x ∈ segment ℝ (γ.vertices[a]'(Nat.lt_of_succ_lt hi))
            (γ.vertices[a + 1]'hi) ∩
          segment ℝ (γ.vertices[b]'(Nat.lt_of_succ_lt hj))
            (γ.vertices[b + 1]'hj) :=
    ⟨hxi_parent, hxj_parent⟩
  simpa [hparent_empty] using hx_inter
