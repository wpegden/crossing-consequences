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
      hcarrier_arcs, hchain_arcs, hfirst_attach, hlast_attach⟩
  have hcurve_from_certificates :
      arcs.Nodup →
        2 ≤ arcs.length →
          (∀ γ : PolygonalArc, γ ∈ arcs → γ.target = (arcs.formPerm γ).source) →
            (∀ γ : PolygonalArc, γ ∈ arcs →
              γ.carrier ∩ (arcs.formPerm γ).carrier = {γ.target}) →
              (∀ γ δ : PolygonalArc, γ ∈ arcs → δ ∈ arcs →
                δ ≠ γ → δ ≠ arcs.formPerm γ → arcs.formPerm δ ≠ γ →
                  Disjoint γ.carrier δ.carrier) →
                ∃ J : SimpleClosedPolygonalCurve,
                  J.edgeArcs = arcs.toFinset ∧
                    J.carrier =
                      ⋃ γ : {γ : PolygonalArc // γ ∈ arcs.toFinset}, γ.1.carrier ∧
                      ∀ γ0 : PolygonalArc, arcs.head? = some γ0 →
                        ∃ γ : {γ : PolygonalArc // γ ∈ J.edgeArcs}, γ.1 = γ0 := by
    intro hnodup hlen hadj hend hnonadj
    exact SimpleClosedPolygonalCurveOfCyclicArcList arcs hnodup hlen hadj hend hnonadj
  sorry
