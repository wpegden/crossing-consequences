import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointCrossingDiskConnector]
lemma EndpointCrossingDiskConnector
    (rho gate : EuclideanSpace ℝ (Fin 2))
    (Delta Sector C E BetaOld H Bad :
      Set (EuclideanSpace ℝ (Fin 2))) :
    rho ≠ gate →
      gate ∈ Sector →
        Sector ⊆ Delta →
          openSegment ℝ rho gate ⊆ Sector →
            Sector ∩ (C ∪ E ∪ BetaOld ∪ H ∪ Bad) =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
              rho ∉ C ∪ E ∪ Bad →
                ∃ Γ : PolygonalArc,
                  Γ.source = rho ∧
                    Γ.target = gate ∧
                      Γ.carrier ⊆
                          ({rho, gate} : Set (EuclideanSpace ℝ (Fin 2))) ∪
                            Sector ∧
                        Γ.carrier ⊆
                            ({rho} : Set (EuclideanSpace ℝ (Fin 2))) ∪
                              Delta ∧
                          Γ.relativeInterior ⊆ Sector ∧
                            Γ.relativeInterior ∩
                                (C ∪ E ∪ BetaOld ∪ H ∪ Bad) =
                              (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                              Γ.carrier ∩ (C ∪ E ∪ Bad) =
                                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                Γ.carrier ∩ (BetaOld ∪ H) ⊆
                                  ({rho} :
                                    Set (EuclideanSpace ℝ (Fin 2))) := by
-- BODY
  sorry
