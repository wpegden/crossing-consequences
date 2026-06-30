import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.FinitePolygonalPerturbation
import Tablet.FinitePolygonalSet
import Tablet.PolygonalArcCollar
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: PuncturedArcSideCopy]
lemma PuncturedArcSideCopy
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Z : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2))) :
    K.carrier = H →
      Aarc.source = Barc.source →
        Aarc.target = Barc.target →
          BplusArc.source = Aarc.target →
            Aarc.source ≠ Aarc.target →
              Aarc.target ≠ BplusArc.target →
                Aarc.source ≠ BplusArc.target →
                  Aarc.carrier ∩ Barc.carrier =
                      ({Aarc.source, Aarc.target} :
                        Set (EuclideanSpace ℝ (Fin 2))) →
                    Aarc.carrier ∩ BplusArc.carrier =
                        ({Aarc.target} : Set (EuclideanSpace ℝ (Fin 2))) →
                      Barc.carrier ∩ BplusArc.carrier =
                          ({Aarc.target} : Set (EuclideanSpace ℝ (Fin 2))) →
                        BplusArc.carrier ∩ H =
                            ({Aarc.target, BplusArc.target} :
                              Set (EuclideanSpace ℝ (Fin 2))) →
                          Rbeta ⊆ H →
                            BplusArc.target ∈ Rbeta →
                              Rbeta ∩ (Barc.carrier ∪ BplusArc.carrier) =
                                  ({BplusArc.target} :
                                    Set (EuclideanSpace ℝ (Fin 2))) →
                                BplusArc.target ∉ Aarc.carrier →
                                  (∀ p : EuclideanSpace ℝ (Fin 2),
                                    p ∈ XA ↔
                                      p ∈ Aarc.carrier \
                                          ({Aarc.source, Aarc.target} :
                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                        p ∈ H) →
                                    Z ⊆ H →
                                      Z ∩
                                          ((XA :
                                              Set (EuclideanSpace ℝ (Fin 2))) ∪
                                            ({Aarc.source, BplusArc.target} :
                                              Set (EuclideanSpace ℝ (Fin 2)))) =
                                        ∅ →
                                        (∀ p q : EuclideanSpace ℝ (Fin 2),
                                          p ≠ q →
                                            segment ℝ p q ⊆ Aarc.carrier ∩ H →
                                              False) →
                                          (∀ p : EuclideanSpace ℝ (Fin 2),
                                            p ∈ XA →
                                              ∃ i : ℕ,
                                                ∃ hi : i + 1 < Aarc.vertices.length,
                                                  p ∈
                                                      openSegment ℝ Aarc.vertices[i]
                                                        Aarc.vertices[i + 1] ∧
                                                    ∃! s :
                                                        EuclideanSpace ℝ (Fin 2) ×
                                                          EuclideanSpace ℝ (Fin 2),
                                                      s ∈ K.segments ∧
                                                        p ∈ openSegment ℝ s.1 s.2 ∧
                                                          ¬ ∃ c : ℝ,
                                                            s.2 - s.1 =
                                                              c •
                                                                (Aarc.vertices[i + 1] -
                                                                  Aarc.vertices[i])) →
                                            ∃ B' : PolygonalArc,
                                            ∃ Xnew : Finset (EuclideanSpace ℝ (Fin 2)),
                                              B'.source = Aarc.source ∧
                                                B'.target = BplusArc.target ∧
                                                  B'.carrier ∩ Aarc.carrier =
                                                    ({Aarc.source} :
                                                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                    B'.carrier ∩
                                                        (Barc.carrier ∪ BplusArc.carrier) =
                                                      ({Aarc.source, BplusArc.target} :
                                                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                      B'.carrier ∩ Rbeta =
                                                        ({BplusArc.target} :
                                                          Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                        Disjoint B'.carrier Z ∧
                                                          (∀ p :
                                                            EuclideanSpace ℝ (Fin 2),
                                                            p ∈ Xnew ↔
                                                              p ∈ B'.relativeInterior ∧
                                                                p ∈ H) ∧
                                                            Xnew.card ≤ XA.card ∧
                                                              (∀ p :
                                                                EuclideanSpace ℝ (Fin 2),
                                                                p ∈ Xnew →
                                                                  ∃ i : ℕ,
                                                                    ∃ hi :
                                                                      i + 1 <
                                                                        B'.vertices.length,
                                                                      ∃ s :
                                                                        EuclideanSpace ℝ
                                                                            (Fin 2) ×
                                                                          EuclideanSpace ℝ
                                                                            (Fin 2),
                                                                        s ∈ K.segments ∧
                                                                          p ∈
                                                                            openSegment ℝ
                                                                              B'.vertices[i]
                                                                              B'.vertices[i + 1] ∧
                                                                            p ∈
                                                                              openSegment ℝ
                                                                                s.1 s.2 ∧
                                                                              ¬ ∃ c : ℝ,
                                                                                s.2 - s.1 =
                                                                                  c •
                                                                                    (B'.vertices[i + 1] -
                                                                                      B'.vertices[i])) := by
-- BODY
  sorry
