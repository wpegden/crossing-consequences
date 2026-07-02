import Tablet.GeometricArcDrawing
import Tablet.UnitCircle
import Tablet.UnitCirclesIntersectionsAtMostTwo

open Classical
open scoped BigOperators
open scoped Real
noncomputable section

-- [TABLET NODE: UnitCircleRetainedArcDrawingAssembly]
lemma UnitCircleRetainedArcDrawingAssembly
    (P : Finset (EuclideanSpace ℝ (Fin 2)))
    {ι : Type} (A : Finset ι) (endpoint : ι → Sym2 P)
    (center arcStart arcEnd : ι → P)
    (carrier arcInterior : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (γ : ι → Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2))
    (h_endpoint_eq : ∀ i ∈ A, endpoint i = Sym2.mk (arcStart i) (arcEnd i))
    (h_endpoints_distinct : ∀ i ∈ A,
      (arcStart i : EuclideanSpace ℝ (Fin 2)) ≠
        (arcEnd i : EuclideanSpace ℝ (Fin 2)))
    (h_endpoints_on_circle : ∀ i ∈ A,
      (arcStart i : EuclideanSpace ℝ (Fin 2)) ∈
          UnitCircle (center i : EuclideanSpace ℝ (Fin 2)) ∧
        (arcEnd i : EuclideanSpace ℝ (Fin 2)) ∈
          UnitCircle (center i : EuclideanSpace ℝ (Fin 2)))
    (h_arc_param : ∀ i ∈ A,
      Continuous (γ i) ∧
        Function.Injective (γ i) ∧
          (∀ t, γ i t ∈ UnitCircle (center i : EuclideanSpace ℝ (Fin 2))) ∧
            γ i ⟨0, by simp⟩ =
              (arcStart i : EuclideanSpace ℝ (Fin 2)) ∧
              γ i ⟨1, by simp⟩ =
                (arcEnd i : EuclideanSpace ℝ (Fin 2)) ∧
                carrier i = Set.range (γ i) ∧
                  arcInterior i =
                    Set.range
                      (fun t : {t : ℝ // 0 < t ∧ t < 1} =>
                        γ i
                          ⟨t.1, ⟨le_of_lt t.2.1,
                            le_of_lt t.2.2⟩⟩))
    (h_carrier_circle : ∀ i ∈ A, carrier i ⊆
      UnitCircle (center i : EuclideanSpace ℝ (Fin 2)))
    (h_no_vertex_in_interior : ∀ i ∈ A, ∀ v : P,
      (v : EuclideanSpace ℝ (Fin 2)) ∉ arcInterior i)
    (h_same_center_disjoint : ∀ i ∈ A, ∀ j ∈ A,
      center i = center j → i ≠ j →
        arcInterior i ∩ arcInterior j = ∅) :
    ∀ (G : SimpleGraph P) [Fintype G.edgeSet],
      G.edgeFinset = A.image endpoint →
        ∃ D : GeometricArcDrawing G,
          (D.localPairCount : ℝ) ≤ 2 * (P.card : ℝ) ^ 2 := by
-- BODY
  sorry
