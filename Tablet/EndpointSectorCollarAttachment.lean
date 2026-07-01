import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.EndpointSectorSideCorridor
import Tablet.EndpointSidePrefixAttachment
import Tablet.FinitePolygonalPerturbation
import Tablet.FinitePolygonalSet
import Tablet.IsolatedBranchComponentBypass
import Tablet.PolygonalArc
import Tablet.PolygonalArcCollar
import Tablet.PositiveSeparation

open Classical
noncomputable section

-- [TABLET NODE: EndpointSectorCollarAttachment]
lemma EndpointSectorCollarAttachment
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad StartSector DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XA : Finset (EuclideanSpace ℝ (Fin 2))) :
    K.carrier = H →
      Set.Finite Bad →
        (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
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
                                    (∀ p q : EuclideanSpace ℝ (Fin 2),
                                      p ≠ q →
                                        segment ℝ p q ⊆ Aarc.carrier ∩ H →
                                          False) →
                                      (∀ p : EuclideanSpace ℝ (Fin 2),
                                        p ∈ XA →
                                          p ∉
                                              (K.points :
                                                Set (EuclideanSpace ℝ (Fin 2))) ∧
                                            ∃ j : ℕ,
                                              ∃ hj : j + 1 < Aarc.vertices.length,
                                                p ∈
                                                    openSegment ℝ
                                                      Aarc.vertices[j]
                                                      Aarc.vertices[j + 1] ∧
                                              ∃! s :
                                                EuclideanSpace ℝ (Fin 2) ×
                                                  EuclideanSpace ℝ (Fin 2),
                                                s ∈ K.segments ∧
                                                  p ∈ openSegment ℝ s.1 s.2 ∧
                                                    ¬ ∃ c : ℝ,
                                                      s.2 - s.1 =
                                                        c •
                                                          (Aarc.vertices[j + 1] -
                                                            Aarc.vertices[j])) →
                                        (∀ p : EuclideanSpace ℝ (Fin 2),
                                          p ∈ XA →
                                            ∃ s :
                                              EuclideanSpace ℝ (Fin 2) ×
                                                EuclideanSpace ℝ (Fin 2),
                                              ∃ ρ : ℝ,
                                                0 < ρ ∧
                                                  s ∈ K.segments ∧
                                                    p ∈ openSegment ℝ s.1 s.2 ∧
                                                      Metric.ball p ρ ∩ H =
                                                        Metric.ball p ρ ∩
                                                          segment ℝ s.1 s.2 ∧
                                                        ((p ∈ Rbeta ∧
                                                            segment ℝ s.1 s.2 ⊆
                                                              Rbeta ∧
                                                              Metric.ball p ρ ∩ Rbeta =
                                                                Metric.ball p ρ ∩
                                                                  segment ℝ s.1 s.2) ∨
                                                          (p ∉ Rbeta ∧
                                                            Metric.ball p ρ ∩ Rbeta =
                                                              (∅ :
                                                                Set
                                                                  (EuclideanSpace ℝ
                                                                    (Fin 2)))))) →
                                        (∀ p : EuclideanSpace ℝ (Fin 2),
                                          p ∈ XA →
                                            p ∈ Rbeta →
                                              ∃ ρ : ℝ,
                                                0 < ρ ∧
                                                  ∃ U C :
                                                    Set
                                                      (EuclideanSpace ℝ
                                                        (Fin 2)),
                                                    ∃ a b :
                                                      EuclideanSpace ℝ
                                                        (Fin 2),
                                                      a ≠ b ∧
                                                        IsOpen U ∧
                                                          U ⊆ Metric.ball p ρ ∧
                                                            ComplementComponent
                                                              Uᶜ C ∧
                                                              a ∈ C ∧
                                                                b ∈ C ∧
                                                                  U ∩
                                                                      (Aarc.carrier ∪
                                                                        Barc.carrier ∪
                                                                          BplusArc.carrier ∪
                                                                            Rbeta ∪ H ∪
                                                                              Bad) =
                                                                    (∅ :
                                                                      Set
                                                                        (EuclideanSpace ℝ
                                                                          (Fin 2))) ∧
                                                                    ∃ Incoming Outgoing :
                                                                      PolygonalArc,
                                                                      Incoming.target = a ∧
                                                                        Outgoing.source = b ∧
                                                                          Incoming.carrier ∩
                                                                              U =
                                                                            ({a} :
                                                                              Set
                                                                                (EuclideanSpace ℝ
                                                                                  (Fin 2))) ∧
                                                                            Outgoing.carrier ∩
                                                                                U =
                                                                              ({b} :
                                                                                Set
                                                                                  (EuclideanSpace ℝ
                                                                                    (Fin 2))) ∧
                                                                              Disjoint
                                                                                Incoming.carrier
                                                                                Outgoing.carrier ∧
                                                                                Incoming.relativeInterior ∩
                                                                                    (Aarc.carrier ∪
                                                                                      Barc.carrier ∪
                                                                                        BplusArc.carrier ∪
                                                                                          Rbeta ∪ H ∪
                                                                                            Bad) =
                                                                                  (∅ :
                                                                                    Set
                                                                                      (EuclideanSpace ℝ
                                                                                        (Fin 2))) ∧
                                                                                    Outgoing.relativeInterior ∩
                                                                                        (Aarc.carrier ∪
                                                                                          Barc.carrier ∪
                                                                                            BplusArc.carrier ∪
                                                                                              Rbeta ∪ H ∪
                                                                                                Bad) =
                                                                                      (∅ :
                                                                                        Set
                                                                                          (EuclideanSpace ℝ
                                                                                            (Fin 2))) ∧
                                                                                      ∃ LeftPiece RightPiece :
                                                                                        PolygonalArc,
                                                                                        LeftPiece.target =
                                                                                            Incoming.source ∧
                                                                                          Outgoing.target =
                                                                                              RightPiece.source ∧
                                                                                            LeftPiece.carrier ∩
                                                                                                Incoming.carrier =
                                                                                              ({Incoming.source} :
                                                                                                Set
                                                                                                  (EuclideanSpace ℝ
                                                                                                    (Fin 2))) ∧
                                                                                              Outgoing.carrier ∩
                                                                                                  RightPiece.carrier =
                                                                                                ({Outgoing.target} :
                                                                                                  Set
                                                                                                    (EuclideanSpace ℝ
                                                                                                      (Fin 2))) ∧
                                                                                                LeftPiece.carrier ∩
                                                                                                    U =
                                                                                                  (∅ :
                                                                                                    Set
                                                                                                      (EuclideanSpace ℝ
                                                                                                        (Fin 2))) ∧
                                                                                                  RightPiece.carrier ∩
                                                                                                      U =
                                                                                                    (∅ :
                                                                                                      Set
                                                                                                        (EuclideanSpace ℝ
                                                                                                          (Fin 2))) ∧
                                                                                                    Disjoint
                                                                                                      LeftPiece.carrier
                                                                                                      Outgoing.carrier ∧
                                                                                                      Disjoint
                                                                                                        LeftPiece.carrier
                                                                                                        RightPiece.carrier ∧
                                                                                                        Disjoint
                                                                                                          Incoming.carrier
                                                                                                          RightPiece.carrier ∧
                                                                                                          Incoming.source ∉
                                                                                                            (Aarc.carrier ∪
                                                                                                              Barc.carrier ∪
                                                                                                                BplusArc.carrier ∪
                                                                                                                  Rbeta ∪ H ∪
                                                                                                                    Bad) ∧
                                                                                                            Outgoing.target ∉
                                                                                                              (Aarc.carrier ∪
                                                                                                                Barc.carrier ∪
                                                                                                                  BplusArc.carrier ∪
                                                                                                                    Rbeta ∪ H ∪
                                                                                                                      Bad) ∧
                                                                                                              LeftPiece.relativeInterior ∩
                                                                                                                  (Aarc.carrier ∪
                                                                                                                    Barc.carrier ∪
                                                                                                                      BplusArc.carrier ∪
                                                                                                                        Rbeta ∪ H ∪
                                                                                                                          Bad) =
                                                                                                                (∅ :
                                                                                                                  Set
                                                                                                                    (EuclideanSpace ℝ
                                                                                                                      (Fin 2))) ∧
                                                                                                                RightPiece.relativeInterior ∩
                                                                                                                    (Aarc.carrier ∪
                                                                                                                      Barc.carrier ∪
                                                                                                                        BplusArc.carrier ∪
                                                                                                                          Rbeta ∪ H ∪
                                                                                                                            Bad) =
                                                                                                                    (∅ :
                                                                                                                      Set
                                                                                                                        (EuclideanSpace ℝ
                                                                                                                          (Fin 2)))) →
                                      Aarc.source ∈ StartSector →
                                          StartSector ∩
                                                (Aarc.carrier ∪ Barc.carrier ∪
                                                  BplusArc.carrier ∪ Rbeta ∪
                                                    H ∪ Bad) =
                                              ({Aarc.source} :
                                                Set (EuclideanSpace ℝ (Fin 2))) →
                                              Aarc.target ∈ DeltaX →
                                                BplusArc.target ∈ DeltaX →
                                                  BplusArc.carrier ⊆ DeltaX →
                                                    Qx ⊆ DeltaX →
                                                      Convex ℝ Qx →
                                                        Aarc.target ∈ closure Qx →
                                                          (∃ q : EuclideanSpace ℝ (Fin 2),
                                                            q ∈ Qx ∧
                                                              q ≠ BplusArc.target) →
                                                            BplusArc.target ∈ Qx →
                                                              Aarc.target ∉ Qx →
                                                                Qx ∩
                                                                (Aarc.carrier ∪
                                                                  Barc.carrier ∪
                                                                    BplusArc.carrier ∪
                                                                      Rbeta ∪ H) =
                                                              ({BplusArc.target} :
                                                                Set
                                                                  (EuclideanSpace ℝ
                                                                    (Fin 2))) →
                                                                Nonempty
                                                                  (EndpointSectorSideCorridor
                                                                    Aarc Barc BplusArc
                                                                    Rbeta H Bad DeltaX Qx
                                                                    K XA) := by
-- BODY
  sorry
