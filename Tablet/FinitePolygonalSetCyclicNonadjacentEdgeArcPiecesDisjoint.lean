import Tablet.FinitePolygonalSetCyclicTraversalCuts

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicNonadjacentEdgeArcPiecesDisjoint]
lemma FinitePolygonalSetCyclicNonadjacentEdgeArcPiecesDisjoint
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (D : FinitePolygonalSetCyclicTraversalCuts J K)
    (p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points})
    (m n : ℕ)
    (hm : m < (D.arcPieceOrder p).length)
    (hn : n < (D.arcPieceOrder p).length)
    (hneq :
      D.pieceArc ((D.arcPieceOrder p)[n]'hn) ≠
        D.pieceArc ((D.arcPieceOrder p)[m]'hm))
    (hnot_succ :
      D.pieceArc ((D.arcPieceOrder p)[n]'hn) ≠
        J.successor (D.pieceArc ((D.arcPieceOrder p)[m]'hm)))
    (hnot_pred :
      J.successor (D.pieceArc ((D.arcPieceOrder p)[n]'hn)) ≠
        D.pieceArc ((D.arcPieceOrder p)[m]'hm)) :
    Disjoint
      (D.pieceCarrier ((D.arcPieceOrder p)[m]'hm))
      (D.pieceCarrier ((D.arcPieceOrder p)[n]'hn)) := by
-- BODY
  let i : D.pieceIndex := (D.arcPieceOrder p)[m]'hm
  let j : D.pieceIndex := (D.arcPieceOrder p)[n]'hn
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
  have hpiece_subset_arc :
      ∀ q : D.pieceIndex, D.pieceCarrier q ⊆ (D.pieceArc q).1.carrier := by
    intro q x hx
    rw [(D.pieceArc q).1.carrier_eq]
    exact ⟨(D.pieceSegmentIndex q).1, (D.pieceSegmentIndex q).2,
      hpiece_subset_parent q hx⟩
  have hdisj_arcs : Disjoint (D.pieceArc i).1.carrier (D.pieceArc j).1.carrier := by
    exact J.nonadjacent_disjoint (D.pieceArc i) (D.pieceArc j)
      (by simpa [i, j] using hneq)
      (by simpa [i, j] using hnot_succ)
      (by simpa [i, j] using hnot_pred)
  exact (Disjoint.mono (hpiece_subset_arc i) (hpiece_subset_arc j)) hdisj_arcs
