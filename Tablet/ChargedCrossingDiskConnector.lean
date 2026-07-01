import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: ChargedCrossingDiskConnector]
lemma ChargedCrossingDiskConnector
    (gateIn gateOut q : EuclideanSpace ℝ (Fin 2))
    (K : FinitePolygonalSet)
    (Delta C E BetaOld H Bad :
      Set (EuclideanSpace ℝ (Fin 2))) :
    K.carrier = H →
      gateIn ≠ gateOut →
        q ∈ openSegment ℝ gateIn gateOut →
          segment ℝ gateIn gateOut ⊆ Delta →
            openSegment ℝ gateIn gateOut ∩
                (C ∪ E ∪ BetaOld ∪ Bad) =
              (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
              openSegment ℝ gateIn gateOut ∩ H =
                ({q} : Set (EuclideanSpace ℝ (Fin 2))) →
                q ∉ Bad →
                  q ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2))) →
                    (∃! t : EuclideanSpace ℝ (Fin 2) ×
                        EuclideanSpace ℝ (Fin 2),
                      t ∈ K.segments ∧
                        q ∈ openSegment ℝ t.1 t.2 ∧
                          ¬ ∃ c : ℝ, t.2 - t.1 =
                            c • (gateOut - gateIn)) →
                      ∃ Γ : PolygonalArc,
                        Γ.source = gateIn ∧
                          Γ.target = gateOut ∧
                            Γ.carrier ⊆ Delta ∧
                              q ∈ Γ.relativeInterior ∧
                                Γ.relativeInterior ∩
                                    (C ∪ E ∪ BetaOld ∪ Bad) =
                                  (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                  Γ.relativeInterior ∩ H =
                                    ({q} :
                                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                                    q ∉ Bad ∧
                                      q ∉
                                        (K.points :
                                          Set (EuclideanSpace ℝ (Fin 2))) ∧
                                        ∃ j : ℕ,
                                          ∃ hj : j + 1 < Γ.vertices.length,
                                            q ∈
                                                openSegment ℝ Γ.vertices[j]
                                                  Γ.vertices[j + 1] ∧
                                              ∃! t :
                                                EuclideanSpace ℝ (Fin 2) ×
                                                  EuclideanSpace ℝ (Fin 2),
                                                t ∈ K.segments ∧
                                                  q ∈
                                                      openSegment ℝ t.1 t.2 ∧
                                                    ¬ ∃ c : ℝ,
                                                      t.2 - t.1 =
                                                        c •
                                                          (Γ.vertices[j + 1] -
                                                            Γ.vertices[j]) := by
-- BODY
  sorry
