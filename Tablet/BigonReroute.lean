import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.BigonCorridorSideCopy
import Tablet.FinitePolygonalPerturbation
import Tablet.FinitePolygonalSet
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArcCollar
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: BigonReroute]
lemma BigonReroute {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (alpha beta : G.edgeFinset) (u : V)
    (x y terminalSideGate terminalCollarGate terminalGate : EuclideanSpace ℝ (Fin 2))
    (A B Bplus Rbeta H DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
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
                            (∃ Aarc : PolygonalArc,
                              Aarc.carrier = A ∧
                                Aarc.source = D.vertexPlacement u ∧ Aarc.target = x) →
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
                                                              (∀ p : EuclideanSpace ℝ (Fin 2),
                                                                p ∈ XA → p ∉ Rbeta) →
                                                                x ∈ DeltaX →
                                                                y ∈ DeltaX →
                                                                  terminalSideGate ∈ DeltaX →
                                                                    terminalCollarGate ∈ DeltaX →
                                                                      terminalGate ∈ DeltaX →
                                                                        Bplus ⊆ DeltaX →
                                                                          Qx ⊆ DeltaX →
                                                                            y ∈ Qx →
                                                                              terminalGate ∈ Qx →
                                                                                terminalSideGate ≠ terminalCollarGate →
                                                                                  terminalCollarGate ≠ terminalGate →
                                                                                    terminalGate ≠ y →
                                                                                      terminalSideGate ∉
                                                                                        (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) →
                                                                                        terminalCollarGate ∉
                                                                                          (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) →
                                                                                          x ∉ Qx →
                                                                                            Qx ∩
                                                                                                (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) =
                                                                                              ({y} :
                                                                                                Set (EuclideanSpace ℝ (Fin 2))) →
                                                                                              (∃ TerminalIncomingPiece : PolygonalArc,
                                                                                                ∃ TerminalSidePiece : PolygonalArc,
                                                                                                ∃ TerminalAttachment : PolygonalArc,
                                                                                                ∃ TerminalArc : PolygonalArc,
                                                                                                  TerminalIncomingPiece.target =
                                                                                                      terminalSideGate ∧
                                                                                                    TerminalIncomingPiece.carrier ⊆
                                                                                                      DeltaX ∧
                                                                                                      TerminalIncomingPiece.carrier ∩
                                                                                                          (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) =
                                                                                                        (∅ :
                                                                                                          Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                        TerminalIncomingPiece.carrier ∩ Qx =
                                                                                                          (∅ :
                                                                                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                          TerminalSidePiece.source =
                                                                                                              terminalSideGate ∧
                                                                                                            TerminalSidePiece.target =
                                                                                                                terminalCollarGate ∧
                                                                                                              TerminalSidePiece.carrier ⊆
                                                                                                                DeltaX ∧
                                                                                                                TerminalSidePiece.carrier ∩
                                                                                                                    (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) =
                                                                                                                  (∅ :
                                                                                                                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                                  TerminalSidePiece.carrier ∩ Qx =
                                                                                                                    (∅ :
                                                                                                                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                                    TerminalIncomingPiece.carrier ∩
                                                                                                                        TerminalSidePiece.carrier =
                                                                                                                      ({terminalSideGate} :
                                                                                                                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                                      TerminalAttachment.source =
                                                                                                                          terminalCollarGate ∧
                                                                                                                        TerminalAttachment.target =
                                                                                                                            terminalGate ∧
                                                                                                                          TerminalAttachment.carrier ⊆
                                                                                                                            DeltaX ∧
                                                                                                                            TerminalAttachment.carrier ∩
                                                                                                                                (A ∪ B ∪ Bplus ∪ Rbeta ∪ H) =
                                                                                                                              (∅ :
                                                                                                                                Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                                              TerminalIncomingPiece.carrier ∩
                                                                                                                                  TerminalAttachment.carrier =
                                                                                                                                (∅ :
                                                                                                                                  Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                                                TerminalSidePiece.carrier ∩
                                                                                                                                    TerminalAttachment.carrier =
                                                                                                                                  ({terminalCollarGate} :
                                                                                                                                    Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                                                  TerminalAttachment.carrier ∩ Qx =
                                                                                                                                    ({terminalGate} :
                                                                                                                                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                                                                    TerminalArc.source =
                                                                                                                                        terminalGate ∧
                                                                                                                                      TerminalArc.target = y ∧
                                                                                                                                        TerminalArc.carrier ⊆ Qx ∧
                                                                                                                                          TerminalAttachment.carrier ∩
                                                                                                                                              TerminalArc.carrier =
                                                                                                                                            ({terminalGate} :
                                                                                                                                              Set (EuclideanSpace ℝ (Fin 2)))) →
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
