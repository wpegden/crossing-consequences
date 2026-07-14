import Tablet.BigonRerouteSpliceCount
import Tablet.EndpointSidePrefixConstruction
import Tablet.FinitePolygonalSet
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalArcFromEndpointGluedPieces
import Tablet.PolygonalSideStrips
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: BigonReroute]
lemma BigonReroute {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (alpha beta : G.edgeFinset) (u : V)
    (x y : EuclideanSpace ℝ (Fin 2))
    (A B Bplus Rbeta H DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (Aarc : PolygonalArc)
    (S : PolygonalSideStrips Aarc)
    (SelectedSide : Set (EuclideanSpace ℝ (Fin 2)))
    (XA XB : Finset (EuclideanSpace ℝ (Fin 2))) :
    alpha ≠ beta →
      u ∈ alpha.1 →
        u ∈ beta.1 →
          x ∈ D.crossingSet →
            x ∈ (D.edgeArc alpha).relativeInterior →
              x ∈ (D.edgeArc beta).relativeInterior →
                y ∈ (D.edgeArc beta).relativeInterior →
                  y ≠ x →
                  A ⊆ (D.edgeArc alpha).carrier →
                    B ⊆ (D.edgeArc beta).carrier →
                      Bplus ⊆ (D.edgeArc beta).carrier →
                        Rbeta =
                            (D.edgeArc beta).carrier \
                              ((B ∪ Bplus) \
                                ({y} : Set (EuclideanSpace ℝ (Fin 2)))) →
                          H =
                              (⋃ edge : G.edgeFinset,
                                  if edge = alpha then
                                    (D.edgeArc edge).carrier \
                                      (A \
                                        ({D.vertexPlacement u, x} :
                                          Set (EuclideanSpace ℝ (Fin 2))))
                                  else if edge = beta then
                                    (D.edgeArc edge).carrier \
                                      ((B \
                                          ({D.vertexPlacement u, x} :
                                            Set (EuclideanSpace ℝ (Fin 2)))) ∪
                                        (Bplus \
                                          ({x, y} :
                                            Set (EuclideanSpace ℝ (Fin 2)))))
                                  else
                                    (D.edgeArc edge).carrier) ∪
                                {p : EuclideanSpace ℝ (Fin 2) |
                                  ∃ v : V, v ≠ u ∧ p = D.vertexPlacement v} →
                            (Tail : BigonRerouteOrderedBetaTailData
                              G D beta u y B Bplus Rbeta H) →
                            Aarc.carrier = A →
                                Aarc.source = D.vertexPlacement u →
                                Aarc.target = x →
                                  (SelectedSide = S.leftStrip ∨
                                    SelectedSide = S.rightStrip) →
                                    D.vertexPlacement u ∈ closure SelectedSide →
                              (∃ Barc : PolygonalArc,
                                Barc.carrier = B ∧
                                  Barc.source = D.vertexPlacement u ∧ Barc.target = x) →
                                (∃ BplusArc : PolygonalArc,
                                  BplusArc.carrier = Bplus ∧
                                    BplusArc.source = x ∧ BplusArc.target = y) →
                                  D.vertexPlacement u ∈ A →
                                    x ∈ A →
                                      D.vertexPlacement u ∈ B →
                                        x ∈ B →
                                          x ∈ Bplus →
                                            y ∈ Bplus →
                                              A ∩ B =
                                                ({D.vertexPlacement u, x} :
                                                  Set (EuclideanSpace ℝ (Fin 2))) →
                                                B ∩ Bplus =
                                                  ({x} :
                                                    Set (EuclideanSpace ℝ (Fin 2))) →
                                                  Bplus \ ({x} :
                                                    Set (EuclideanSpace ℝ (Fin 2))) ⊆
                                                      (D.edgeArc beta).relativeInterior →
                                                    (∀ p, p ∈ Bplus → p ∈ D.crossingSet → p = x) →
                                                      (∀ v : V,
                                                        D.vertexPlacement v ∈ Bplus → False) →
                                                        (∃ K : FinitePolygonalSet, K.carrier = H) →
                                                          (∀ v : V,
                                                            v ≠ u → D.vertexPlacement v ∈ H) →
                                                          (∀ p : EuclideanSpace ℝ (Fin 2),
                                                              p ∈ XA ↔
                                                                p ∈ A \
                                                                  ({D.vertexPlacement u, x} :
                                                                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                  p ∈ H) →
                                                              (∃ Aclean : PolygonalArc,
                                                                ∃ Kclean : FinitePolygonalSet,
                                                                  Aclean = Aarc ∧
                                                                    Aclean.carrier = A ∧
                                                                    Aclean.source = D.vertexPlacement u ∧
                                                                      Aclean.target = x ∧
                                                                        Kclean.carrier = H ∧
                                                                          (∀ p : EuclideanSpace ℝ (Fin 2),
                                                                            p ∈ XA →
                                                                              p ∉
                                                                                  (Kclean.points :
                                                                                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                ∃ j : ℕ,
                                                                                  ∃ hj : j + 1 < Aclean.vertices.length,
                                                                                    p ∈
                                                                                        openSegment ℝ
                                                                                          Aclean.vertices[j]
                                                                                          Aclean.vertices[j + 1] ∧
                                                                                      ∃! s :
                                                                                        EuclideanSpace ℝ (Fin 2) ×
                                                                                          EuclideanSpace ℝ (Fin 2),
                                                                                        s ∈ Kclean.segments ∧
                                                                                          p ∈ openSegment ℝ s.1 s.2 ∧
                                                                                            ¬ ∃ c : ℝ,
                                                                                              s.2 - s.1 =
                                                                                                c •
                                                                                                  (Aclean.vertices[j + 1] -
                                                                                                    Aclean.vertices[j])) ∧
                                                                            (∀ p : EuclideanSpace ℝ (Fin 2),
                                                                              p ∈ XA →
                                                                                ∃ s :
                                                                                  EuclideanSpace ℝ (Fin 2) ×
                                                                                    EuclideanSpace ℝ (Fin 2),
                                                                                  ∃ ρ : ℝ,
                                                                                    0 < ρ ∧
                                                                                      s ∈ Kclean.segments ∧
                                                                                        p ∈ openSegment ℝ s.1 s.2 ∧
                                                                                          Metric.ball p ρ ∩ H =
                                                                                            Metric.ball p ρ ∩
                                                                                              segment ℝ s.1 s.2 ∧
                                                                                            ((p ∈ Rbeta ∧
                                                                                                segment ℝ s.1 s.2 ⊆
                                                                                                  Rbeta ∧
                                                                                                  Metric.ball p ρ ∩ Rbeta =
                                                                                                    Metric.ball p ρ ∩
                                                                                                      segment ℝ s.1 s.2) ∨
                                                                                              (p ∉ Rbeta ∧
                                                                                                Metric.ball p ρ ∩ Rbeta =
                                                                                                  (∅ :
                                                                                                    Set
                                                                                                      (EuclideanSpace ℝ
                                                                                                        (Fin 2))))))) →
                                                              x ∈ DeltaX →
                                                                  y ∈ DeltaX →
                                                                    Bplus ⊆ DeltaX →
                                                                      Qx ⊆ DeltaX →
                                                                        Convex ℝ Qx →
                                                                          x ∈ closure Qx →
                                                                            (∃ q : EuclideanSpace ℝ (Fin 2),
                                                                              q ∈ Qx ∧ q ≠ y) →
                                                                              y ∈ Qx →
                                                                                x ∉ Qx →
                                                                                  Qx ∩
                                                                                  (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) =
                                                                                ({y} :
                                                                                  Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                  (T : TerminalSectorAccess
                                                                                    (A ∪ B ∪ Bplus ∪ Rbeta ∪ H)
                                                                                    DeltaX Qx y) →
                                                                                  (∀ Bad : Set (EuclideanSpace ℝ (Fin 2)),
                                                                                      Set.Finite Bad →
                                                                                        ∃ h : EuclideanSpace ℝ (Fin 2),
                                                                                          ∃ Vin : Set (EuclideanSpace ℝ (Fin 2)),
                                                                                            ∃ predecessor : PolygonalArc,
                                                                                              ∃ approach : PolygonalArc,
                                                                                                ∃ lastGate : EuclideanSpace ℝ (Fin 2),
                                                                                            predecessor.carrier ⊆ SelectedSide ∩ Vin ∧
                                                                                              approach.carrier ⊆ SelectedSide ∩ Vin ∧
                                                                                                predecessor.target = lastGate ∧
                                                                                                  approach.source = lastGate ∧
                                                                                                    predecessor.carrier ∩ approach.carrier =
                                                                                                      ({lastGate} :
                                                                                                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                      approach.target = h ∧
                                                                                                        approach.carrier ∩
                                                                                                            segment ℝ h (T.terminalGate Bad) =
                                                                                                          ({h} :
                                                                                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                          Disjoint predecessor.carrier
                                                                                                            (segment ℝ h
                                                                                                              (T.terminalGate Bad)) ∧
                                                                                            IsOpen Vin ∧
                                                                                              Convex ℝ Vin ∧
                                                                                                h ∈ Vin ∧
                                                                                                  h ≠ T.terminalGate Bad ∧
                                                                                                    h ∉
                                                                                                        (A ∪ B ∪ Bplus ∪ Rbeta ∪ H ∪ Bad) ∧
                                                                                                      Vin ⊆ DeltaX ∧
                                                                                                        Vin ∩ Qx =
                                                                                                          (∅ :
                                                                                                            Set
                                                                                                              (EuclideanSpace ℝ
                                                                                                                (Fin 2))) ∧
                                                                                                          Vin ∩
                                                                                                              ((A ∪ B ∪ Bplus ∪ Rbeta ∪ H) ∪ Bad) =
                                                                                                            (∅ :
                                                                                                              Set
                                                                                                                (EuclideanSpace ℝ
                                                                                                                  (Fin 2))) ∧
                                                                                                            T.terminalGate Bad ∈ closure Vin ∧
                                                                                                              T.terminalGate Bad ∉ Vin ∧
                                                                                                                segment ℝ h (T.terminalGate Bad) ⊆
                                                                                                                  Vin ∪
                                                                                                                    ({T.terminalGate Bad} :
                                                                                                                      Set
                                                                                                                        (EuclideanSpace ℝ
                                                                                                                          (Fin 2))) ∧
                                                                                                                  openSegment ℝ h (T.terminalGate Bad) ⊆
                                                                                                                    Vin ∧
                                                                                                                    segment ℝ h (T.terminalGate Bad) ∩
                                                                                                                        (T.terminalRegion Bad ∪
                                                                                                                          ({T.terminalGate Bad} :
                                                                                                                            Set
                                                                                                                              (EuclideanSpace ℝ
                                                                                                                                (Fin 2)))) =
                                                                                                                      ({T.terminalGate Bad} :
                                                                                                                        Set
                                                                                                                          (EuclideanSpace ℝ
                                                                                                                            (Fin 2))) ∧
                                                                                                                      closure Vin ∩
                                                                                                                          closure (T.terminalRegion Bad) =
                                                                                                                        ({T.terminalGate Bad} :
                                                                                                                          Set
                                                                                                                            (EuclideanSpace ℝ
                                                                                                                              (Fin 2))) ∧
                                                                                                                        Vin ∩ T.terminalRegion Bad =
                                                                                                                          (∅ :
                                                                                                                            Set
                                                                                                                              (EuclideanSpace ℝ
                                                                                                                                (Fin 2)))) →
                                                              (∀ p : EuclideanSpace ℝ (Fin 2),
                                                                p ∈ XB ↔
                                                                  p ∈ B \
                                                                    ({D.vertexPlacement u, x} :
                                                                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                    p ∈ H) →
                                                                ∃ B' : PolygonalArc,
                                                                ∃ D' : OrdinaryPolygonalDrawing G,
                                                                  D'.vertexPlacement =
                                                                      D.vertexPlacement ∧
                                                                    (∀ edge : G.edgeFinset,
                                                                      edge ≠ beta →
                                                                        D'.edgeArc edge =
                                                                          D.edgeArc edge) ∧
                                                                    B'.carrier ⊆
                                                                        (D'.edgeArc beta).carrier ∧
                                                                      B'.source =
                                                                          D.vertexPlacement u ∧
                                                                        B'.target = y ∧
                                                                          B'.carrier ∩ A =
                                                                            ({D.vertexPlacement u} :
                                                                              Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                            B'.carrier ∩ (B ∪ Bplus) =
                                                                              ({D.vertexPlacement u, y} :
                                                                                Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                              B'.carrier ∩ Rbeta =
                                                                                ({y} :
                                                                                  Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                (∀ v : V, v ≠ u →
                                                                                  D.vertexPlacement v ∉
                                                                                    B'.carrier) ∧
                                                                                  D'.crossingSet.card +
                                                                                      XB.card + 1 ≤
                                                                                    D.crossingSet.card +
                                                                                      XA.card := by
-- BODY
  sorry
