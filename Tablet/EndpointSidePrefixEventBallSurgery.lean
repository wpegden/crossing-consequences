import Tablet.FinitePolygonalSet
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixEventBallSurgery]
lemma EndpointSidePrefixEventBallSurgery
    (P : PolygonalArc)
    (SelectedSide H Rbeta Bad Forbidden TerminalChain StartSector :
      Set (EuclideanSpace ℝ (Fin 2)))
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
        Set.Finite (P.carrier ∩ TerminalChain) →
          (∃ hfirst : 0 + 1 < P.vertices.length,
            segment ℝ P.vertices[0] P.vertices[1] ⊆
                StartSector ∪ ({P.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
              openSegment ℝ P.vertices[0] P.vertices[1] ⊆ StartSector) →
          (∀ p : EuclideanSpace ℝ (Fin 2),
            p ∈ XA →
              p ≠ P.source ∧ p ≠ P.target ∧
                ∀ hfirst : 0 + 1 < P.vertices.length,
                  p ∉ segment ℝ P.vertices[0] P.vertices[1]) →
          (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
            SelectedSide ∩ (Rbeta ∪ Bad) =
              (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
              SelectedSide ∩ H ⊆
                ⋃ p ∈ (XA : Set (EuclideanSpace ℝ (Fin 2))),
                  Metric.ball p (eventRadius p) →
                (∀ p : EuclideanSpace ℝ (Fin 2),
                  p ∈ XA →
                    p ∉ (K.points : Set (EuclideanSpace ℝ (Fin 2)))) →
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
                    (∀ p q : EuclideanSpace ℝ (Fin 2),
                      p ∈ XA → q ∈ XA → p ≠ q →
                        Disjoint
                          (Metric.closedBall p (eventRadius p))
                          (Metric.closedBall q (eventRadius q))) →
      ∃ (Pclean : PolygonalArc)
          (xClean active : Finset (EuclideanSpace ℝ (Fin 2)))
          (charge entryGate exitGate :
            EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
          (surgeryRadius : EuclideanSpace ℝ (Fin 2) → ℝ)
          (connector : EuclideanSpace ℝ (Fin 2) → PolygonalArc)
          (retained : EuclideanSpace ℝ (Fin 2) →
            Set (EuclideanSpace ℝ (Fin 2))),
        Pclean.source = P.source ∧
          Pclean.target = P.target ∧
            Pclean.carrier ⊆
              SelectedSide ∪
                ({Pclean.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
            Pclean.relativeInterior ⊆ SelectedSide ∧
              Pclean.relativeInterior ∩ Forbidden =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
              Set.Finite (Pclean.carrier ∩ TerminalChain) ∧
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
                      charge z ∈ active ∧ charge z ∈ XA ∧
                        z ∈ Metric.ball (charge z) (surgeryRadius (charge z))) ∧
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
                  (∀ p : EuclideanSpace ℝ (Fin 2),
                    p ∈ active →
                      p ∈ XA ∧
                        0 < surgeryRadius p ∧
                          surgeryRadius p < eventRadius p ∧
                            entryGate p ∈ Metric.sphere p (surgeryRadius p) ∧
                              exitGate p ∈ Metric.sphere p (surgeryRadius p) ∧
                                entryGate p ≠ exitGate p ∧
                                  (connector p).source = entryGate p ∧
                                    (connector p).target = exitGate p ∧
                                      (connector p).relativeInterior ⊆
                                        SelectedSide ∩
                                          Metric.ball p (surgeryRadius p) ∧
                                      Pclean.carrier =
                                        retained p ∪ (connector p).carrier ∧
                                        retained p ∩
                                            Metric.ball p (surgeryRadius p) =
                                          (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                          (connector p).carrier ∩ retained p =
                                            ({entryGate p, exitGate p} :
                                              Set (EuclideanSpace ℝ (Fin 2))) ∧
                                            Set.Subsingleton
                                              (Pclean.relativeInterior ∩ H ∩
                                                Metric.ball p (surgeryRadius p))) ∧
                  Pclean.carrier \
                      (⋃ p ∈ (active : Set (EuclideanSpace ℝ (Fin 2))),
                        Metric.ball p (surgeryRadius p)) ⊆
                    P.carrier \
                      (⋃ p ∈ (active : Set (EuclideanSpace ℝ (Fin 2))),
                        Metric.ball p (surgeryRadius p)) := by
-- BODY
  sorry
