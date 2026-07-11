import Tablet.OrdinaryDrawingImage
import Tablet.PlaneFaceData
import Tablet.SimpleClosedPolygonalCurve
import Tablet.SimpleClosedPolygonalCurveOfCyclicArcList
import Tablet.DeleteNonbridgeReturnPathWitness
import Tablet.DeleteNonbridgePathArcList
import Mathlib.Combinatorics.SimpleGraph.Acyclic

open Classical
noncomputable section

-- [TABLET NODE: DeleteNonbridgeSimpleClosedCurveWitness]
lemma DeleteNonbridgeSimpleClosedCurveWitness {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] [DecidableRel G.Adj] (D : OrdinaryPolygonalDrawing G)
    (hD : D.crossingSet.card = 0) (A : PlaneFaceData G D) (e : G.edgeFinset)
    (hconn : G.Connected) (he : ¬ G.IsBridge e.1) :
    ∃ d : G.Dart, d.edge = e.1 ∧
      ∃ J : SimpleClosedPolygonalCurve,
        J.carrier ⊆ OrdinaryDrawingImage G D ∧
          ∃ γ : {γ : PolygonalArc // γ ∈ J.edgeArcs},
            γ.1.carrier = (A.dartArc d).carrier ∧
              γ.1.source = (A.dartArc d).source ∧
                γ.1.target = (A.dartArc d).target := by
-- BODY
  classical
  rcases DeleteNonbridgeReturnPathWitness G e he with ⟨d, hd, p, hp⟩
  rcases DeleteNonbridgePathArcList G D A d p hp with
    ⟨q, hq_eq, hq_path, hq_nonempty, arcs, harcs, hd_mem_arcs, hhead_arcs,
      hcarrier_arcs, hchain_arcs, hfirst_attach, hlast_attach, harcs_nodup,
      hq_darts_length_two, harcs_length_three, hd_not_mem_path_arcs,
      hform_endpoint⟩
  have harcs_length_two : 2 ≤ arcs.length :=
    le_trans (by decide : 2 ≤ 3) harcs_length_three
  have h_adjacent_intersection :
      ∀ γ : PolygonalArc, γ ∈ arcs →
        γ.carrier ∩ (arcs.formPerm γ).carrier = {γ.target} := by
    sorry
  have h_nonadjacent_disjoint :
      ∀ γ δ : PolygonalArc, γ ∈ arcs → δ ∈ arcs →
        δ ≠ γ → δ ≠ arcs.formPerm γ → arcs.formPerm δ ≠ γ →
          Disjoint γ.carrier δ.carrier := by
    sorry
  rcases SimpleClosedPolygonalCurveOfCyclicArcList arcs harcs_nodup harcs_length_two
      hform_endpoint h_adjacent_intersection h_nonadjacent_disjoint with
    ⟨J, hJ_edges, hJ_carrier, hhead_edge⟩
  refine ⟨d, hd, J, ?_, ?_⟩
  · intro x hx
    rw [hJ_carrier] at hx
    rcases Set.mem_iUnion.mp hx with ⟨γ, hxγ⟩
    have hγ_mem_arcs : γ.1 ∈ arcs := List.mem_toFinset.mp γ.2
    exact hcarrier_arcs γ.1 hγ_mem_arcs hxγ
  · rcases hhead_edge (A.dartArc d) hhead_arcs with ⟨γ, hγ⟩
    refine ⟨γ, ?_, ?_, ?_⟩ <;> rw [hγ]
