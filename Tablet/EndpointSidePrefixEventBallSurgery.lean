import Tablet.FinitePolygonalSet
import Tablet.FinitePointLineAvoidance
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixEventBallSurgery]
lemma EndpointSidePrefixEventBallSurgery
    (P predecessor approach : PolygonalArc)
    (SelectedSide H Rbeta Bad Forbidden StartSector EndpointControl :
      Set (EuclideanSpace ℝ (Fin 2)))
    (h terminalGate : EuclideanSpace ℝ (Fin 2))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (eventRadius : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsOpen SelectedSide →
      P.carrier ⊆
        SelectedSide ∪ ({P.source} : Set (EuclideanSpace ℝ (Fin 2))) →
      P.relativeInterior ⊆ SelectedSide →
      P.relativeInterior ∩ Forbidden =
        (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
        SelectedSide ∩ Forbidden =
          (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
        K.carrier = H →
        h ≠ terminalGate →
        Set.Finite
          (P.carrier ∩
            (predecessor.carrier ∪ approach.carrier ∪
              segment ℝ h terminalGate)) →
          P.source ∈ EndpointControl →
          P.target ∈ EndpointControl →
          (∃ hfirst : 0 + 1 < P.vertices.length,
            segment ℝ P.vertices[0] P.vertices[1] ⊆
                StartSector ∪ ({P.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
              openSegment ℝ P.vertices[0] P.vertices[1] ⊆ StartSector ∧
              segment ℝ P.vertices[0] P.vertices[1] ⊆ EndpointControl) →
          predecessor.carrier ∪ approach.carrier ∪
              segment ℝ h terminalGate ⊆ EndpointControl →
          StartSector ∩ H =
            (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
          (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
            SelectedSide ∩ (Rbeta ∪ Bad) =
              (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
              SelectedSide ∩ H ⊆
                ⋃ p ∈ (XA : Set (EuclideanSpace ℝ (Fin 2))),
                  Metric.ball p (eventRadius p) →
                (∀ p : EuclideanSpace ℝ (Fin 2),
                    p ∈ XA →
                      0 < eventRadius p ∧
                        Convex ℝ
                          (SelectedSide ∩ Metric.ball p (eventRadius p)) ∧
                        ∃ s :
                          EuclideanSpace ℝ (Fin 2) ×
                            EuclideanSpace ℝ (Fin 2),
                          s ∈ K.segments ∧
                            p ∈ openSegment ℝ s.1 s.2 ∧
                              Metric.ball p (eventRadius p) ∩ H =
                                Metric.ball p (eventRadius p) ∩
                                  segment ℝ s.1 s.2 ∧
                              Metric.ball p (eventRadius p) ∩ Rbeta =
                                (∅ : Set (EuclideanSpace ℝ (Fin 2)))) →
                    (∀ p : EuclideanSpace ℝ (Fin 2),
                      p ∈ XA →
                        Disjoint
                          (Metric.closedBall p (eventRadius p))
                          EndpointControl) →
                    (∀ p q : EuclideanSpace ℝ (Fin 2),
                      p ∈ XA → q ∈ XA → p ≠ q →
                        Disjoint
                          (Metric.closedBall p (eventRadius p))
                          (Metric.closedBall q (eventRadius q))) →
      ∃ (Pclean : PolygonalArc)
          (xClean : Finset (EuclideanSpace ℝ (Fin 2)))
          (charge :
            EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
        Pclean.source = P.source ∧
          Pclean.target = P.target ∧
            Pclean.carrier ⊆
              SelectedSide ∪
                ({Pclean.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            Pclean.relativeInterior ⊆ SelectedSide ∧
              Pclean.relativeInterior ∩ Forbidden =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
              Set.Finite
                (Pclean.carrier ∩
                  (predecessor.carrier ∪ approach.carrier ∪
                    segment ℝ h terminalGate)) ∧
                (∃ hfirst : 0 + 1 < Pclean.vertices.length,
                  segment ℝ Pclean.vertices[0] Pclean.vertices[1] ⊆
                      StartSector ∪
                        ({Pclean.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                    openSegment ℝ Pclean.vertices[0] Pclean.vertices[1] ⊆
                      StartSector) ∧
                Pclean.vertices.Nodup ∧
                  (∀ ⦃i j : ℕ⦄,
                    (hi : i + 1 < Pclean.vertices.length) →
                      (hj : j + 1 < Pclean.vertices.length) →
                        i < j →
                          (segment ℝ Pclean.vertices[i] Pclean.vertices[i + 1] ∩
                              segment ℝ Pclean.vertices[j] Pclean.vertices[j + 1]) =
                            if j = i + 1 then {Pclean.vertices[j]} else ∅) ∧
                    (∀ ⦃i k : ℕ⦄,
                      (hi : i + 1 < Pclean.vertices.length) →
                        (hk : k < Pclean.vertices.length) →
                          k ≠ i → k ≠ i + 1 →
                            Pclean.vertices[k] ∉
                              openSegment ℝ
                                Pclean.vertices[i] Pclean.vertices[i + 1]) ∧
                  (∀ z : EuclideanSpace ℝ (Fin 2),
                    z ∈ xClean ↔ z ∈ Pclean.relativeInterior ∧ z ∈ H) ∧
                  (∀ z : EuclideanSpace ℝ (Fin 2),
                    z ∈ xClean →
                      charge z ∈ XA ∧
                        z ∈ Metric.ball (charge z) (eventRadius (charge z))) ∧
                  (∀ z w : EuclideanSpace ℝ (Fin 2),
                    z ∈ xClean → w ∈ xClean →
                      charge z = charge w → z = w) ∧
                  (∀ z : EuclideanSpace ℝ (Fin 2),
                    z ∈ xClean →
                      z ∉ Bad ∧
                        z ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2))) ∧
                          ∃ j : ℕ,
                            ∃ hj : j + 1 < Pclean.vertices.length,
                              z ∈ openSegment ℝ
                                  Pclean.vertices[j] Pclean.vertices[j + 1] ∧
                                ∃! s :
                                  EuclideanSpace ℝ (Fin 2) ×
                                    EuclideanSpace ℝ (Fin 2),
                                  s ∈ K.segments ∧
                                    z ∈ openSegment ℝ s.1 s.2 ∧
                                      ¬ ∃ c : ℝ,
                                        s.2 - s.1 =
                                          c • (Pclean.vertices[j + 1] -
                                            Pclean.vertices[j])) ∧
                  Pclean.carrier \
                      (⋃ p ∈ (XA : Set (EuclideanSpace ℝ (Fin 2))),
                        Metric.ball p (eventRadius p)) ⊆
                    P.carrier \
                      (⋃ p ∈ (XA : Set (EuclideanSpace ℝ (Fin 2))),
                        Metric.ball p (eventRadius p)) := by
-- BODY
  sorry
