import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.FinitePolygonalPerturbation
import Tablet.FinitePolygonalSet
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: InnermostLensReroute]
lemma InnermostLensReroute {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (alpha beta : G.edgeFinset) (u : V)
    (r s : EuclideanSpace ℝ (Fin 2))
    (Carc Earc : PolygonalArc)
    (H : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XC XE : Finset (EuclideanSpace ℝ (Fin 2))) :
    alpha ≠ beta →
      u ∈ alpha.1 →
        u ∈ beta.1 →
          r ∈ D.crossingSet →
            s ∈ D.crossingSet →
              r ≠ s →
                r ∈ (D.edgeArc alpha).relativeInterior →
                  s ∈ (D.edgeArc alpha).relativeInterior →
                    r ∈ (D.edgeArc beta).relativeInterior →
                      s ∈ (D.edgeArc beta).relativeInterior →
                        Carc.source = r →
                          Carc.target = s →
                            Earc.source = r →
                              Earc.target = s →
                                Carc.carrier ⊆ (D.edgeArc alpha).carrier →
                                  Earc.carrier ⊆ (D.edgeArc beta).carrier →
                                    Carc.carrier ∩ Earc.carrier =
                                        ({r, s} :
                                          Set (EuclideanSpace ℝ (Fin 2))) →
                                      (Carc.carrier \
                                          ({r, s} :
                                            Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                          (D.edgeArc beta).carrier =
                                        (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                        (Earc.carrier \
                                            ({r, s} :
                                              Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                            (D.edgeArc alpha).carrier =
                                          (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                          H =
                                              (⋃ edge : G.edgeFinset,
                                                  if edge = alpha then
                                                    (D.edgeArc edge).carrier \
                                                      (Carc.carrier \
                                                        ({r, s} :
                                                          Set (EuclideanSpace ℝ
                                                            (Fin 2))))
                                                  else if edge = beta then
                                                    (D.edgeArc edge).carrier \
                                                      (Earc.carrier \
                                                        ({r, s} :
                                                          Set (EuclideanSpace ℝ
                                                            (Fin 2))))
                                                  else
                                                    (D.edgeArc edge).carrier) ∪
                                                {p : EuclideanSpace ℝ (Fin 2) |
                                                  ∃ v : V,
                                                    p = D.vertexPlacement v} →
                                            K.carrier = H →
                                              (∀ p : EuclideanSpace ℝ (Fin 2),
                                                p ∈ XC ↔
                                                  p ∈ Carc.carrier \
                                                      ({r, s} :
                                                        Set (EuclideanSpace ℝ
                                                          (Fin 2))) ∧
                                                    p ∈ H) →
                                                (∀ p : EuclideanSpace ℝ (Fin 2),
                                                  p ∈ XE ↔
                                                    p ∈ Earc.carrier \
                                                        ({r, s} :
                                                          Set (EuclideanSpace ℝ
                                                            (Fin 2))) ∧
                                                      p ∈ H) →
                                                  ∃ D' : OrdinaryPolygonalDrawing G,
                                                    D'.vertexPlacement =
                                                        D.vertexPlacement ∧
                                                      (∀ edge : G.edgeFinset,
                                                        edge ≠ beta →
                                                          D'.edgeArc edge =
                                                            D.edgeArc edge) ∧
                                                        D'.crossingSet.card +
                                                            XE.card + 2 ≤
                                                          D.crossingSet.card +
                                                            XC.card := by
-- BODY
  sorry
