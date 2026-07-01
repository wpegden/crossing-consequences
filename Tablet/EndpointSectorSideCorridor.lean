import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointSectorSideCorridor]
structure EndpointSectorSideCorridor
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2))) where
-- BODY
  carrier_eq : K.carrier = H
  n : ℕ
  piece : ℕ → PolygonalArc
  xNew : Finset (EuclideanSpace ℝ (Fin 2))
  charge : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  first_source : (piece 0).source = Aarc.source
  last_target : (piece n).target = BplusArc.target
  consecutive_sources :
    ∀ i : ℕ, i < n →
      (piece i).target = (piece (i + 1)).source
  consecutive_meets :
    ∀ i : ℕ, i < n →
      (piece i).carrier ∩ (piece (i + 1)).carrier =
        ({(piece i).target} : Set (EuclideanSpace ℝ (Fin 2)))
  nonconsecutive_disjoint :
    ∀ i j : ℕ, i ≤ n → j ≤ n → i + 1 < j →
      Disjoint (piece i).carrier (piece j).carrier
  internal_gates_avoid :
    ∀ i : ℕ, i < n →
      (piece i).target ∉
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad)
  relative_interiors_avoid :
    ∀ i : ℕ, i ≤ n →
      (piece i).relativeInterior ∩
          (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
            Rbeta ∪ Bad) =
        (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  xNew_spec :
    ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ xNew ↔
        (∃ i : ℕ, i ≤ n ∧ z ∈ (piece i).relativeInterior) ∧
          z ∈ H
  charge_mem :
    ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ xNew → charge z ∈ XA ∧ charge z ∉ Rbeta
  charge_injective :
    ∀ z w : EuclideanSpace ℝ (Fin 2),
      z ∈ xNew → w ∈ xNew → charge z = charge w → z = w
  xNew_clean :
    ∀ z : EuclideanSpace ℝ (Fin 2),
      z ∈ xNew →
        z ∉ Bad ∧
          z ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2))) ∧
            ∃ i : ℕ,
              i ≤ n ∧
                ∃ j : ℕ,
                  ∃ hj : j + 1 < (piece i).vertices.length,
                    z ∈
                        openSegment ℝ
                          (piece i).vertices[j]
                          (piece i).vertices[j + 1] ∧
                      ∃! s :
                        EuclideanSpace ℝ (Fin 2) ×
                          EuclideanSpace ℝ (Fin 2),
                        s ∈ K.segments ∧
                          z ∈ openSegment ℝ s.1 s.2 ∧
                            ¬ ∃ c : ℝ,
                              s.2 - s.1 =
                                c •
                                  ((piece i).vertices[j + 1] -
                                    (piece i).vertices[j])
  same_beta_bypass :
    ∀ p : EuclideanSpace ℝ (Fin 2),
      p ∈ XA →
        p ∈ Rbeta →
          ∃ i : ℕ,
            i ≤ n ∧
              (piece i).relativeInterior ∩ H =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                (piece i).relativeInterior ∩ Rbeta =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_clause :
    ∃ m : ℕ,
      m + 1 = n ∧
        (piece n).carrier ⊆ Qx ∧
          (piece n).source ∈ Qx ∧
            (piece n).source ≠ BplusArc.target ∧
              (piece m).carrier ∩ Qx =
                ({(piece n).source} : Set (EuclideanSpace ℝ (Fin 2)))
