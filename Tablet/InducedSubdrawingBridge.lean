import Tablet.OrdinaryPolygonalDrawing

open Classical
noncomputable section

-- [TABLET NODE: InducedSubdrawingBridge]
lemma InducedSubdrawingBridge {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G) (S : Set V)
    [Fintype S] [Fintype (G.induce S).edgeSet] :
    ∃ DX : OrdinaryPolygonalDrawing (G.induce S),
      DX.vertexPlacement = (fun v : S => D.vertexPlacement v.1) ∧
        (∀ ed : (G.induce S).edgeFinset,
          ∃ eG : G.edgeFinset,
            eG.1 = Sym2.map (Subtype.val : S → V) ed.1 ∧
              (∀ v : V, v ∈ eG.1 → v ∈ S) ∧
              DX.edgeArc ed = D.edgeArc eG) ∧
        (∀ p : EuclideanSpace ℝ (Fin 2),
          p ∈ DX.crossingSet ↔
            ∃ e₁ e₂ : G.edgeFinset,
              e₁ ≠ e₂ ∧
                (∀ v : V, v ∈ e₁.1 → v ∈ S) ∧
                  (∀ v : V, v ∈ e₂.1 → v ∈ S) ∧
                    p ∈ (D.edgeArc e₁).relativeInterior ∧
                      p ∈ (D.edgeArc e₂).relativeInterior) ∧
          (D.adjacentEdgeCrossingCount = 0 →
            ∀ ⦃p : EuclideanSpace ℝ (Fin 2)⦄ ⦃e₁ e₂ : G.edgeFinset⦄,
              e₁ ≠ e₂ →
                p ∈ (D.edgeArc e₁).relativeInterior →
                  p ∈ (D.edgeArc e₂).relativeInterior →
                    ¬ ∃ v : V, v ∈ e₁.1 ∧ v ∈ e₂.1) := by
-- BODY
  sorry
