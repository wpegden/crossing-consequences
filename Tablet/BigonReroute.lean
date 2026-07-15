import Tablet.BigonRerouteSpliceCount
import Tablet.BigonRerouteContactOldEdgeOwner
import Tablet.BigonRerouteFinitePresentationLocalBranch
import Tablet.EndpointSidePrefixConstruction
import Tablet.FinitePolygonalSet
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PolygonalArcFromEndpointGluedPieces
import Tablet.PolygonalSideStrips

open Classical
noncomputable section

-- [TABLET NODE: BigonReroute]
lemma BigonReroute {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (alpha beta : G.edgeFinset) (u : V)
    (x y : EuclideanSpace ℝ (Fin 2))
    (A B Bplus Rbeta H Bad DeltaX Qx
      TerminalSideRegion TerminalBridgeRegion :
        Set (EuclideanSpace ℝ (Fin 2)))
    (terminalGate terminalSideSource quadrantGate :
      EuclideanSpace ℝ (Fin 2))
    (eventRadius : EuclideanSpace ℝ (Fin 2) → ℝ)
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
                              Disjoint Aarc.carrier Rbeta →
                                Aarc.source = D.vertexPlacement u →
                                Aarc.target = x →
                                  (SelectedSide = S.leftStrip ∨
                                    SelectedSide = S.rightStrip) →
                                    D.vertexPlacement u ∈ closure SelectedSide →
                              (∃ StartSector : Set (EuclideanSpace ℝ (Fin 2)),
                                IsOpen StartSector ∧
                                  Convex ℝ StartSector ∧
                                    StartSector ⊆ SelectedSide ∧
                                      D.vertexPlacement u ∈ closure StartSector ∧
                                        D.vertexPlacement u ∉ StartSector ∧
                                          StartSector ∩
                                              ((A ∪ B ∪ Bplus ∪ Rbeta ∪ H) ∪ Bad) =
                                            (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                          (∀ p : EuclideanSpace ℝ (Fin 2),
                                            p ∈ XA →
                                              Disjoint
                                                (Metric.closedBall p (eventRadius p))
                                                (closure StartSector))) →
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
                                                        Set.Finite Bad →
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
                                                                          (∀ v : V,
                                                                            v ≠ u →
                                                                              D.vertexPlacement v ∈
                                                                                (Kclean.points :
                                                                                  Set
                                                                                    (EuclideanSpace ℝ
                                                                                      (Fin 2)))) ∧
                                                                          (Kclean.points :
                                                                              Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad ∧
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
                                                                                0 < eventRadius p ∧
                                                                                Convex ℝ
                                                                                  (SelectedSide ∩
                                                                                    Metric.ball p (eventRadius p)) ∧
                                                                                ∃ s :
                                                                                  EuclideanSpace ℝ (Fin 2) ×
                                                                                    EuclideanSpace ℝ (Fin 2),
                                                                                    s ∈ Kclean.segments ∧
                                                                                        p ∈ openSegment ℝ s.1 s.2 ∧
                                                                                          Metric.ball p (eventRadius p) ∩ H =
                                                                                            Metric.ball p (eventRadius p) ∩
                                                                                              segment ℝ s.1 s.2 ∧
                                                                                            Metric.ball p (eventRadius p) ∩ Rbeta =
                                                                                              (∅ :
                                                                                                Set
                                                                                                  (EuclideanSpace ℝ
                                                                                                    (Fin 2))))) →
                                                              (∀ p q : EuclideanSpace ℝ (Fin 2),
                                                                p ∈ XA → q ∈ XA → p ≠ q →
                                                                  Disjoint
                                                                    (Metric.closedBall p (eventRadius p))
                                                                    (Metric.closedBall q (eventRadius q))) →
                                                                SelectedSide ∩ (B ∪ Bplus ∪ Rbeta ∪ Bad) =
                                                                  (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                  SelectedSide ∩
                                                                      (closure TerminalSideRegion ∪
                                                                        closure TerminalBridgeRegion ∪ closure Qx) =
                                                                    (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                  SelectedSide ∩ H ⊆
                                                                    ⋃ p ∈ (XA : Set (EuclideanSpace ℝ (Fin 2))),
                                                                      Metric.ball p (eventRadius p) →
                                                              x ∈ DeltaX →
                                                                  y ∈ DeltaX →
                                                                    Bplus ⊆ DeltaX →
                                                                      Qx ⊆ DeltaX →
                                                                        Convex ℝ Qx →
                                                                          IsCompact (closure Qx) →
                                                                          x ∈ closure Qx →
                                                                            (∃ q : EuclideanSpace ℝ (Fin 2),
                                                                              q ∈ Qx ∧ q ≠ y) →
                                                                              y ∈ Qx →
                                                                                x ∉ Qx →
                                                                                  Qx ∩
                                                                                  (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) =
                                                                                ({y} :
                                                                                  Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                  IsOpen TerminalSideRegion →
                                                                                    Convex ℝ TerminalSideRegion →
                                                                                      IsCompact (closure TerminalSideRegion) →
                                                                                        TerminalSideRegion ⊆ DeltaX →
                                                                                          (TerminalSideRegion ∪
                                                                                              ({terminalGate, terminalSideSource} :
                                                                                                Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                                                                              ((A ∪ B ∪ Bplus ∪ Rbeta ∪ H) ∪ Bad) =
                                                                                            (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                            terminalGate ∈ DeltaX →
                                                                                              terminalGate ∈ closure TerminalSideRegion →
                                                                                                terminalGate ∉ TerminalSideRegion →
                                                                                                  terminalGate ∉ Qx →
                                                                                                    terminalSideSource ∈ closure TerminalSideRegion →
                                                                                                      terminalSideSource ∈ DeltaX →
                                                                                                        terminalSideSource ∉ TerminalSideRegion →
                                                                                                        terminalGate ≠ terminalSideSource →
                                                                                                        segment ℝ terminalGate terminalSideSource ⊆
                                                                                                          TerminalSideRegion ∪
                                                                                                            ({terminalGate, terminalSideSource} :
                                                                                                              Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                                          openSegment ℝ terminalGate terminalSideSource ⊆
                                                                                                            TerminalSideRegion →
                                                                                                            IsOpen TerminalBridgeRegion →
                                                                                                              Convex ℝ TerminalBridgeRegion →
                                                                                                                IsCompact (closure TerminalBridgeRegion) →
                                                                                                                  TerminalBridgeRegion ⊆ DeltaX →
                                                                                                                    (TerminalBridgeRegion ∪
                                                                                                                        ({terminalSideSource, quadrantGate} :
                                                                                                                          Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                                                                                                        ((A ∪ B ∪ Bplus ∪ Rbeta ∪ H) ∪ Bad) =
                                                                                                                      (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                                                      terminalSideSource ∈ closure TerminalBridgeRegion →
                                                                                                                        terminalSideSource ∉ TerminalBridgeRegion →
                                                                                                                          quadrantGate ∈ closure TerminalBridgeRegion →
                                                                                                                            quadrantGate ∉ TerminalBridgeRegion →
                                                                                                                              terminalSideSource ≠ quadrantGate →
                                                                                                                                segment ℝ terminalSideSource quadrantGate ⊆
                                                                                                                                  TerminalBridgeRegion ∪
                                                                                                                                    ({terminalSideSource, quadrantGate} :
                                                                                                                                      Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                                                                  openSegment ℝ terminalSideSource quadrantGate ⊆
                                                                                                                                    TerminalBridgeRegion →
                                                                                                                                    quadrantGate ∈ Qx →
                                                                                                                                      quadrantGate ≠ y →
                                                                                                                                        segment ℝ terminalSideSource quadrantGate ∩ Qx =
                                                                                                                                          ({quadrantGate} :
                                                                                                                                            Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                                                                          closure TerminalSideRegion ∩
                                                                                                                                              closure TerminalBridgeRegion =
                                                                                                                                            ({terminalSideSource} :
                                                                                                                                              Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                                                                            closure TerminalSideRegion ∩ closure Qx =
                                                                                                                                              (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                                                                              closure TerminalBridgeRegion ∩ closure Qx =
                                                                                                                                                ({quadrantGate} :
                                                                                                                                                  Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                                                                                segment ℝ quadrantGate y ⊆ Qx →
                                                                                                                                                  openSegment ℝ quadrantGate y ∩
                                                                                                                                                      ((A ∪ B ∪ Bplus ∪ Rbeta ∪ H) ∪ Bad) =
                                                                                                                                                    (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                  (∃ h : EuclideanSpace ℝ (Fin 2),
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
                                                                                                            segment ℝ h terminalGate =
                                                                                                          ({h} :
                                                                                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                          Disjoint predecessor.carrier
                                                                                                            (segment ℝ h
                                                                                                              terminalGate) ∧
                                                                                            IsOpen Vin ∧
                                                                                              Convex ℝ Vin ∧
                                                                                                h ∈ Vin ∧
                                                                                                  h ≠ terminalGate ∧
                                                                                                    h ∉
                                                                                                        (A ∪ B ∪ Bplus ∪ Rbeta ∪ H ∪ Bad) ∧
                                                                                                      Vin ⊆ SelectedSide ∧
                                                                                                        x ∈ closure Vin ∧
                                                                                                          (∃ ε : ℝ, 0 < ε ∧
                                                                                                            SelectedSide ∩ Metric.ball x ε ⊆ Vin) ∧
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
                                                                                                            terminalGate ∈ closure Vin ∧
                                                                                                              terminalGate ∉ Vin ∧
                                                                                                                segment ℝ h terminalGate ⊆
                                                                                                                  Vin ∪
                                                                                                                    ({terminalGate} :
                                                                                                                      Set
                                                                                                                        (EuclideanSpace ℝ
                                                                                                                          (Fin 2))) ∧
                                                                                                                  openSegment ℝ h terminalGate ⊆
                                                                                                                    Vin ∧
                                                                                                                    segment ℝ h terminalGate ∩
                                                                                                                        (TerminalSideRegion ∪
                                                                                                                          ({terminalGate} :
                                                                                                                            Set
                                                                                                                              (EuclideanSpace ℝ
                                                                                                                                (Fin 2)))) =
                                                                                                                      ({terminalGate} :
                                                                                                                        Set
                                                                                                                          (EuclideanSpace ℝ
                                                                                                                            (Fin 2))) ∧
                                                                                                                      closure Vin ∩
                                                                                                                          closure TerminalSideRegion =
                                                                                                                        ({terminalGate} :
                                                                                                                          Set
                                                                                                                            (EuclideanSpace ℝ
                                                                                                                              (Fin 2))) ∧
                                                                                                                        closure Vin ∩
                                                                                                                            closure TerminalBridgeRegion =
                                                                                                                          (∅ :
                                                                                                                            Set
                                                                                                                              (EuclideanSpace ℝ
                                                                                                                                (Fin 2))) ∧
                                                                                                                        Vin ∩ TerminalSideRegion =
                                                                                                                          (∅ :
                                                                                                                            Set
                                                                                                                              (EuclideanSpace ℝ
                                                                                                                                (Fin 2))) ∧
                                                                                                                          (∀ p : EuclideanSpace ℝ (Fin 2),
                                                                                                                            p ∈ XA →
                                                                                                                              Disjoint
                                                                                                                                (Metric.closedBall p
                                                                                                                                  (eventRadius p))
                                                                                                                                (closure Vin))) →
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
