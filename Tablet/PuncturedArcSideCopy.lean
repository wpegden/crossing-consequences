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
    (Rbeta H Bad : Set (EuclideanSpace ℝ (Fin 2)))
    (K Kbeta : FinitePolygonalSet)
    (BypassArc BypassEntryArc BypassExitArc :
      EuclideanSpace ℝ (Fin 2) → PolygonalArc)
    (BypassEntryPoint BypassExitPoint BypassSource BypassTarget
      BypassSourceBase BypassTargetBase :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (BypassLocalCorridor :
      EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
    (XA : Finset (EuclideanSpace ℝ (Fin 2))) :
    K.carrier = H →
      Kbeta.carrier = Rbeta →
        (∀ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          s ∈ Kbeta.segments → s ∈ K.segments) →
        Set.Finite Bad →
          (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
            (Kbeta.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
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
                                              ∃ i : ℕ,
                                                ∃ hi : i + 1 < Aarc.vertices.length,
                                                  p ∈
                                                      openSegment ℝ Aarc.vertices[i]
                                                        Aarc.vertices[i + 1] ∧
                                                  p ∉
                                                      (K.points :
                                                        Set (EuclideanSpace ℝ (Fin 2))) ∧
                                              ∃! s :
                                                        EuclideanSpace ℝ (Fin 2) ×
                                                          EuclideanSpace ℝ (Fin 2),
                                                      s ∈ K.segments ∧
                                                        p ∈ openSegment ℝ s.1 s.2 ∧
                                                          (¬ ∃ c : ℝ,
                                                            s.2 - s.1 =
                                                              c •
                                                                (Aarc.vertices[i + 1] -
                                                                  Aarc.vertices[i])) ∧
                                                            ∃ ε : ℝ,
                                                              0 < ε ∧
                                                                Metric.ball p ε ∩ H =
                                                                  Metric.ball p ε ∩
                                                                    segment ℝ s.1 s.2) →
                                            (∀ p : EuclideanSpace ℝ (Fin 2),
                                              p ∈ XA →
                                                p ∈ Rbeta →
                                              ∃! s :
                                                EuclideanSpace ℝ (Fin 2) ×
                                                  EuclideanSpace ℝ (Fin 2),
                                                s ∈ Kbeta.segments ∧
                                                  p ∈ openSegment ℝ s.1 s.2) →
                                            (∀ p : EuclideanSpace ℝ (Fin 2),
                                              p ∈ XA →
                                                p ∈ Rbeta →
                                                  (BypassEntryArc p).source =
                                                      BypassEntryPoint p ∧
                                                    (BypassEntryArc p).target =
                                                      BypassSource p ∧
                                                    (BypassArc p).source =
                                                      BypassSource p ∧
                                                    (BypassArc p).target =
                                                      BypassTarget p ∧
                                                    (BypassExitArc p).source =
                                                      BypassTarget p ∧
                                                    (BypassExitArc p).target =
                                                      BypassExitPoint p ∧
                                                    BypassEntryPoint p ≠
                                                      BypassSource p ∧
                                                    BypassSource p ≠
                                                      BypassTarget p ∧
                                                    BypassTarget p ≠
                                                      BypassExitPoint p ∧
                                                    BypassEntryPoint p ≠
                                                      BypassExitPoint p ∧
                                                    (∃ i : ℕ,
                                                      ∃ hi :
                                                        i + 1 <
                                                          Aarc.vertices.length,
                                                        ∃ tin tp tout : ℝ,
                                                          0 < tin ∧
                                                            tin < tp ∧
                                                              tp < tout ∧
                                                                tout < 1 ∧
                                                                  p =
                                                                    (1 - tp) •
                                                                        Aarc.vertices[i] +
                                                                      tp •
                                                                        Aarc.vertices[i + 1] ∧
                                                                  BypassSourceBase p =
                                                                    (1 - tin) •
                                                                        Aarc.vertices[i] +
                                                                      tin •
                                                                        Aarc.vertices[i + 1] ∧
                                                                  BypassTargetBase p =
                                                                    (1 - tout) •
                                                                        Aarc.vertices[i] +
                                                                      tout •
                                                                        Aarc.vertices[i + 1]) ∧
                                                    ((BypassEntryArc p).carrier ∪
                                                        (BypassExitArc p).carrier) ⊆
                                                      BypassLocalCorridor p ∧
                                                    IsCompact (BypassLocalCorridor p) ∧
                                                    IsCompact
                                                      ((BypassEntryArc p).carrier ∪
                                                        (BypassArc p).carrier ∪
                                                          (BypassExitArc p).carrier ∪
                                                            BypassLocalCorridor p) ∧
                                                    (BypassArc p).carrier ∩
                                                        BypassLocalCorridor p =
                                                      ({BypassSource p,
                                                          BypassTarget p} :
                                                        Set (EuclideanSpace ℝ
                                                          (Fin 2))) ∧
                                                    (BypassEntryArc p).carrier ∩
                                                        (BypassArc p).carrier =
                                                      ({BypassSource p} :
                                                        Set (EuclideanSpace ℝ
                                                          (Fin 2))) ∧
                                                    (BypassExitArc p).carrier ∩
                                                        (BypassArc p).carrier =
                                                      ({BypassTarget p} :
                                                        Set (EuclideanSpace ℝ
                                                          (Fin 2))) ∧
                                                    (BypassEntryArc p).carrier ∩
                                                        (BypassExitArc p).carrier =
                                                      (∅ :
                                                        Set (EuclideanSpace ℝ
                                                          (Fin 2))) ∧
                                                    BypassLocalCorridor p ∩
                                                        (Aarc.carrier ∪
                                                          Barc.carrier ∪
                                                            BplusArc.carrier ∪
                                                              H ∪ Bad) =
                                                      (∅ :
                                                        Set (EuclideanSpace ℝ
                                                          (Fin 2))) ∧
                                                    (BypassArc p).carrier ∩
                                                        (Aarc.carrier ∪
                                                          Barc.carrier ∪
                                                            BplusArc.carrier ∪
                                                              H ∪ Bad) =
                                                      (∅ :
                                                        Set (EuclideanSpace ℝ
                                                          (Fin 2))) ∧
                                                    (∀ q :
                                                      EuclideanSpace ℝ (Fin 2),
                                                      q ∈ XA →
                                                        q ∈ Rbeta →
                                                          q ≠ p →
                                                            Disjoint
                                                              ((BypassEntryArc p).carrier ∪
                                                                (BypassArc p).carrier ∪
                                                                  (BypassExitArc p).carrier ∪
                                                                    BypassLocalCorridor p)
                                                              ((BypassEntryArc q).carrier ∪
                                                                (BypassArc q).carrier ∪
                                                                  (BypassExitArc q).carrier ∪
                                                                    BypassLocalCorridor q))) →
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
                                                        Disjoint B'.relativeInterior Bad ∧
                                                          (∀ p :
                                                            EuclideanSpace ℝ (Fin 2),
                                                            p ∈ Xnew ↔
                                                              p ∈ B'.relativeInterior ∧
                                                                p ∈ H) ∧
                                                            Xnew.card ≤ XA.card ∧
                                                              (∀ p :
                                                                EuclideanSpace ℝ (Fin 2),
                                                                p ∈ Xnew →
                                                                  p ∉ Bad ∧
                                                                    p ∉
                                                                      (K.points :
                                                                        Set (EuclideanSpace ℝ
                                                                          (Fin 2))) ∧
                                                                  ∃ i : ℕ,
                                                                    ∃ hi :
                                                                      i + 1 <
                                                                        B'.vertices.length,
                                                                      p ∈
                                                                          openSegment ℝ
                                                                            B'.vertices[i]
                                                                            B'.vertices[i + 1] ∧
                                                                        ∃! s :
                                                                          EuclideanSpace ℝ
                                                                              (Fin 2) ×
                                                                            EuclideanSpace ℝ
                                                                              (Fin 2),
                                                                          s ∈ K.segments ∧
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
