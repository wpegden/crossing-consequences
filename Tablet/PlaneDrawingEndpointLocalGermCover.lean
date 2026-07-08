import Mathlib.Tactic
import Tablet.CrossingFreeEdgeInteriorDisjoint
import Tablet.OrdinaryPolygonalDrawing
import Tablet.OrdinaryDrawingImageWithoutEdge
import Tablet.PolygonalArc
import Tablet.PolygonalArcCarrierCompact

open Classical
noncomputable section

-- [TABLET NODE: PlaneDrawingEndpointLocalGermCover]
lemma PlaneDrawingEndpointLocalGermCover {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableRel G.Adj]
    (D : OrdinaryPolygonalDrawing G) (hD : D.crossingSet.card = 0)
    (e : G.edgeFinset) (γ : PolygonalArc) :
    D.edgeArc e = γ →
      let hfirst : 1 < γ.vertices.length := Nat.lt_of_succ_le γ.length_ge_two
      let d₀ : EuclideanSpace ℝ (Fin 2) := γ.vertices[1]'hfirst - γ.source
      let hprev : γ.vertices.length - 2 < γ.vertices.length := by
        have hlen := γ.length_ge_two
        omega
      let d₁ : EuclideanSpace ℝ (Fin 2) :=
        γ.vertices[γ.vertices.length - 2]'hprev - γ.target
      ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧
        ∃ initialDirections terminalDirections : Finset (EuclideanSpace ℝ (Fin 2)),
          (∀ v ∈ initialDirections, ¬ ∃ a : ℝ, 0 < a ∧ v = a • d₀) ∧
            (∀ v ∈ terminalDirections, ¬ ∃ a : ℝ, 0 < a ∧ v = a • d₁) ∧
              (Metric.ball γ.source r₀ ∩ OrdinaryDrawingImageWithoutEdge G D e ⊆
                ({γ.source} : Set (EuclideanSpace ℝ (Fin 2))) ∪
                  ⋃ v : {v : EuclideanSpace ℝ (Fin 2) // v ∈ initialDirections},
                    {x | ∃ c : ℝ, 0 ≤ c ∧ x = γ.source + c • v.1}) ∧
                (Metric.ball γ.target r₁ ∩ OrdinaryDrawingImageWithoutEdge G D e ⊆
                  ({γ.target} : Set (EuclideanSpace ℝ (Fin 2))) ∪
                    ⋃ v : {v : EuclideanSpace ℝ (Fin 2) // v ∈ terminalDirections},
                      {x | ∃ c : ℝ, 0 ≤ c ∧ x = γ.target + c • v.1}) := by
-- BODY
  intro hγ
  sorry
