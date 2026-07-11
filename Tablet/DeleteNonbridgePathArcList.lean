import Tablet.OrdinaryDrawingImage
import Tablet.PlaneFaceData
import Mathlib.Combinatorics.SimpleGraph.Paths

open Classical
noncomputable section

-- [TABLET NODE: DeleteNonbridgePathArcList]
lemma DeleteNonbridgePathArcList {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (A : PlaneFaceData G D) (d : G.Dart)
    (p : (G.deleteEdges {s(d.snd, d.fst)}).Walk d.snd d.fst) (hp : p.IsPath) :
    ∃ q : G.Walk d.snd d.fst,
      q = p.mapLe (G.deleteEdges_le {s(d.snd, d.fst)}) ∧
        q.IsPath ∧
          ∃ hq_nonempty : ¬ q.Nil,
            ∃ arcs : List PolygonalArc,
              arcs = (A.dartArc d) :: q.darts.map A.dartArc ∧
                (A.dartArc d) ∈ arcs ∧
                  arcs.head? = some (A.dartArc d) ∧
                    (∀ γ ∈ arcs, γ.carrier ⊆ OrdinaryDrawingImage G D) ∧
                      arcs.IsChain (fun γ δ => γ.target = δ.source) ∧
                        (A.dartArc d).target =
                            (A.dartArc (q.firstDart hq_nonempty)).source ∧
                          (A.dartArc (q.lastDart hq_nonempty)).target =
                            (A.dartArc d).source := by
-- BODY
  classical
  let q : G.Walk d.snd d.fst := p.mapLe (G.deleteEdges_le {s(d.snd, d.fst)})
  have hq_path : q.IsPath := by
    dsimp [q]
    exact hp.mapLe (G.deleteEdges_le {s(d.snd, d.fst)})
  have hq_nonempty : ¬ q.Nil := SimpleGraph.Walk.not_nil_of_ne d.snd_ne_fst
  let arcs : List PolygonalArc := (A.dartArc d) :: q.darts.map A.dartArc
  refine ⟨q, rfl, hq_path, hq_nonempty, arcs, rfl, by simp [arcs], by simp [arcs], ?_,
    ?_, ?_, ?_⟩
  · intro γ hγ x hx
    simp [arcs] at hγ
    rcases hγ with hγ | ⟨d', _hd', hγ⟩
    · subst γ
      rw [A.dartArc_carrier d] at hx
      rw [OrdinaryDrawingImage]
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨A.dartEdge d, hx⟩)
    · subst γ
      rw [A.dartArc_carrier d'] at hx
      rw [OrdinaryDrawingImage]
      exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨A.dartEdge d', hx⟩)
  · have hchainDarts : q.darts.IsChain G.DartAdj :=
      SimpleGraph.Walk.isChain_dartAdj_darts q
    have hchainPath : (q.darts.map A.dartArc).IsChain
        (fun γ δ : PolygonalArc => γ.target = δ.source) := by
      exact List.isChain_map_of_isChain (f := A.dartArc)
        (fun d₁ d₂ hd => by
          rw [A.dartArc_target d₁, A.dartArc_source d₂]
          exact congrArg D.vertexPlacement hd)
        hchainDarts
    have hfirst : ∀ y ∈ (q.darts.map A.dartArc).head?,
        (A.dartArc d).target = y.source := by
      intro y hy
      have hdarts_ne : q.darts ≠ [] := SimpleGraph.Walk.darts_eq_nil.not.mpr hq_nonempty
      have hhead : (q.darts.map A.dartArc).head? =
          some (A.dartArc (q.firstDart hq_nonempty)) := by
        rw [List.head?_eq_some_head]
        · rw [List.head_map]
          rw [q.firstDart_eq_head_darts hq_nonempty]
        · simpa using hdarts_ne
      rw [hhead] at hy
      simp only [Option.mem_def, Option.some.injEq] at hy
      subst y
      rw [A.dartArc_target d, A.dartArc_source (q.firstDart hq_nonempty)]
      rfl
    exact (List.isChain_cons).mpr ⟨hfirst, hchainPath⟩
  · rw [A.dartArc_target d, A.dartArc_source (q.firstDart hq_nonempty)]
    rfl
  · rw [A.dartArc_target (q.lastDart hq_nonempty), A.dartArc_source d]
    rfl
