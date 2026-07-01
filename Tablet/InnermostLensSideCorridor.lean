import Tablet.ChargedCrossingDiskConnector
import Tablet.EndpointCrossingDiskConnector
import Tablet.FiniteControlDiskFamily
import Tablet.FiniteControlDiskRetainedSubarcs
import Tablet.FinitePolygonalSet
import Tablet.OrderedRetainedSubarcFamily
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc
import Tablet.PositiveSeparation
import Tablet.PuncturedSideStripCorridor
import Tablet.RetainedSubarcSideOffset
import Tablet.StraightSegmentDiskOffsetGate

open Classical
noncomputable section

-- [TABLET NODE: InnermostLensSideCorridor]
lemma InnermostLensSideCorridor {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G)
    (alpha beta : G.edgeFinset)
    (r s : EuclideanSpace ℝ (Fin 2))
    (Carc Earc : PolygonalArc)
    (H Bad : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (XC : Finset (EuclideanSpace ℝ (Fin 2))) :
    alpha ≠ beta →
      r ∈ D.crossingSet →
        s ∈ D.crossingSet →
          r ≠ s →
            r ∈ (D.edgeArc alpha).relativeInterior →
              s ∈ (D.edgeArc alpha).relativeInterior →
                r ∈ (D.edgeArc beta).relativeInterior →
                  s ∈ (D.edgeArc beta).relativeInterior →
                    Carc.source = r →
                      Carc.target = s →
                        Earc.source = r →
                          Earc.target = s →
                            Carc.carrier ⊆ (D.edgeArc alpha).carrier →
                              Earc.carrier ⊆ (D.edgeArc beta).carrier →
                                Carc.carrier ∩ Earc.carrier =
                                    ({r, s} : Set (EuclideanSpace ℝ (Fin 2))) →
                                  (Carc.carrier \
                                      ({r, s} : Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                      (D.edgeArc beta).carrier =
                                    (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                      (Earc.carrier \
                                        ({r, s} :
                                          Set (EuclideanSpace ℝ (Fin 2)))) ∩
                                        (D.edgeArc alpha).carrier =
                                      (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                                      H =
                                          (⋃ edge : G.edgeFinset,
                                              if edge = alpha then
                                                (D.edgeArc edge).carrier \
                                                  (Carc.carrier \
                                                    ({r, s} :
                                                      Set (EuclideanSpace ℝ
                                                        (Fin 2))))
                                              else if edge = beta then
                                                (D.edgeArc edge).carrier \
                                                  (Earc.carrier \
                                                    ({r, s} :
                                                      Set (EuclideanSpace ℝ
                                                        (Fin 2))))
                                              else
                                                (D.edgeArc edge).carrier) ∪
                                            {p : EuclideanSpace ℝ (Fin 2) |
                                              ∃ v : V,
                                                p = D.vertexPlacement v} →
                                      K.carrier = H →
                                        Set.Finite Bad →
                                          (K.points :
                                              Set (EuclideanSpace ℝ (Fin 2))) ⊆
                                            Bad →
                                            r ∈ Bad →
                                              s ∈ Bad →
                                                (∀ p q :
                                                  EuclideanSpace ℝ (Fin 2),
                                                  p ≠ q →
                                                    segment ℝ p q ⊆
                                                        Carc.carrier ∩ H →
                                                      False) →
                                                  (∀ p :
                                                    EuclideanSpace ℝ (Fin 2),
                                                    p ∈ XC ↔
                                                      p ∈ Carc.carrier \
                                                          ({r, s} :
                                                            Set
                                                              (EuclideanSpace ℝ
                                                                (Fin 2))) ∧
                                                        p ∈ H) →
                                                    (∀ p :
                                                      EuclideanSpace ℝ (Fin 2),
                                                      p ∈ XC →
                                                        p ∉
                                                            (K.points :
                                                              Set
                                                                (EuclideanSpace ℝ
                                                                  (Fin 2))) ∧
                                                          ∃ j : ℕ,
                                                            ∃ hj :
                                                              j + 1 <
                                                                Carc.vertices.length,
                                                              p ∈
                                                                  openSegment ℝ
                                                                    Carc.vertices[j]
                                                                    Carc.vertices[j + 1] ∧
                                                                ∃! t :
                                                                  EuclideanSpace ℝ
                                                                      (Fin 2) ×
                                                                    EuclideanSpace ℝ
                                                                      (Fin 2),
                                                                  t ∈ K.segments ∧
                                                                    p ∈
                                                                      openSegment ℝ
                                                                        t.1 t.2 ∧
                                                                      ¬ ∃ c : ℝ,
                                                                        t.2 - t.1 =
                                                                          c •
                                                                            (Carc.vertices[j + 1] -
                                                                              Carc.vertices[j])) →
                                                      ∃ Eprime : PolygonalArc,
                                                      ∃ rho sigma :
                                                        EuclideanSpace ℝ (Fin 2),
                                                      ∃ BetaOld : PolygonalArc,
                                                      ∃ n : ℕ,
                                                      ∃ Piece : ℕ → PolygonalArc,
                                                      ∃ Xnew :
                                                        Finset
                                                          (EuclideanSpace ℝ (Fin 2)),
                                                      ∃ charge :
                                                        EuclideanSpace ℝ (Fin 2) →
                                                          EuclideanSpace ℝ (Fin 2),
                                                        0 < n ∧
                                                          rho ∈
                                                              (D.edgeArc beta).relativeInterior ∧
                                                            sigma ∈
                                                                (D.edgeArc beta).relativeInterior ∧
                                                              rho ∈ H ∧
                                                                sigma ∈ H ∧
                                                                  rho ∉ Earc.carrier ∧
                                                                    sigma ∉ Earc.carrier ∧
                                                                      rho ∉ Bad ∧
                                                                        sigma ∉ Bad ∧
                                                                          rho ≠ sigma ∧
                                                                            Eprime.source =
                                                                                rho ∧
                                                                              Eprime.target =
                                                                                  sigma ∧
                                                                                BetaOld.source =
                                                                                    rho ∧
                                                                                  BetaOld.target =
                                                                                      sigma ∧
                                                                                    BetaOld.carrier ⊆
                                                                                        (D.edgeArc beta).carrier ∧
                                                                                      Earc.carrier ⊆
                                                                                          BetaOld.carrier ∧
                                                                                        r ∈
                                                                                            BetaOld.carrier ∧
                                                                                          s ∈
                                                                                              BetaOld.carrier ∧
                                                                                            BetaOld.carrier ∩
                                                                                                Eprime.carrier =
                                                                                              ({rho, sigma} :
                                                                                                Set
                                                                                                  (EuclideanSpace ℝ
                                                                                                    (Fin 2))) ∧
                                                                                (Piece 0).source =
                                                                                    rho ∧
                                                                                  (Piece n).target =
                                                                                      sigma ∧
                                                                                    (∀ i : ℕ,
                                                                                      i < n →
                                                                                        (Piece i).target =
                                                                                          (Piece (i + 1)).source) ∧
                                                                                      (∀ i : ℕ,
                                                                                        i ≤ n →
                                                                                          (Piece i).carrier ⊆
                                                                                            Eprime.carrier) ∧
                                                                                        (∀ i : ℕ,
                                                                                          i < n →
                                                                                            (Piece i).carrier ∩
                                                                                                (Piece (i + 1)).carrier =
                                                                                              ({(Piece i).target} :
                                                                                                Set
                                                                                                  (EuclideanSpace ℝ
                                                                                                    (Fin 2)))) ∧
                                                                                          (∀ i j : ℕ,
                                                                                            i ≤ n →
                                                                                              j ≤ n →
                                                                                                i + 1 < j →
                                                                                                  Disjoint
                                                                                                    (Piece i).carrier
                                                                                                    (Piece j).carrier) ∧
                                                                                            (∀ i : ℕ,
                                                                                              i < n →
                                                                                                (Piece i).target ∉
                                                                                                  (Carc.carrier ∪
                                                                                                    Earc.carrier ∪
                                                                                                      (D.edgeArc beta).carrier ∪
                                                                                                        H ∪ Bad)) ∧
                                                                                              (∀ i : ℕ,
                                                                                                i ≤ n →
                                                                                                  (Piece i).relativeInterior ∩
                                                                                                      (Carc.carrier ∪
                                                                                                        Earc.carrier ∪
                                                                                                          (D.edgeArc beta).carrier ∪
                                                                                                            Bad) =
                                                                                                    (∅ :
                                                                                                      Set
                                                                                                        (EuclideanSpace ℝ
                                                                                                          (Fin 2)))) ∧
                                                                                                Eprime.carrier ∩
                                                                                                    Carc.carrier =
                                                                                                  (∅ :
                                                                                                    Set
                                                                                                      (EuclideanSpace ℝ
                                                                                                        (Fin 2))) ∧
                                                                                                  Eprime.carrier ∩
                                                                                                      Earc.carrier =
                                                                                                    (∅ :
                                                                                                      Set
                                                                                                        (EuclideanSpace ℝ
                                                                                                          (Fin 2))) ∧
                                                                                                    Eprime.carrier ∩
                                                                                                        (D.edgeArc beta).carrier =
                                                                                                      ({rho, sigma} :
                                                                                                        Set
                                                                                                          (EuclideanSpace ℝ
                                                                                                            (Fin 2))) ∧
                                                                                                      Eprime.relativeInterior ∩
                                                                                                          Bad =
                                                                                                        (∅ :
                                                                                                          Set
                                                                                                            (EuclideanSpace ℝ
                                                                                                              (Fin 2))) ∧
                                                                                                        (∀ z :
                                                                                                          EuclideanSpace ℝ
                                                                                                            (Fin 2),
                                                                                                          z ∈ Eprime.relativeInterior ↔
                                                                                                            ∃ i : ℕ,
                                                                                                              i ≤ n ∧
                                                                                                                z ∈
                                                                                                                  (Piece i).relativeInterior) ∧
                                                                                                          (∀ z :
                                                                                                            EuclideanSpace ℝ
                                                                                                              (Fin 2),
                                                                                                            z ∈ Xnew ↔
                                                                                                              z ∈
                                                                                                                  Eprime.relativeInterior ∧
                                                                                                                z ∈ H) ∧
                                                                                                            (∀ z :
                                                                                                              EuclideanSpace ℝ
                                                                                                                (Fin 2),
                                                                                                              z ∈ Xnew →
                                                                                                                charge z ∈ XC) ∧
                                                                                                              (∀ z w :
                                                                                                                EuclideanSpace ℝ
                                                                                                                  (Fin 2),
                                                                                                                z ∈ Xnew →
                                                                                                                  w ∈ Xnew →
                                                                                                                    charge z = charge w →
                                                                                                                      z = w) ∧
                                                                                                                (∀ p :
                                                                                                                  EuclideanSpace ℝ
                                                                                                                    (Fin 2),
                                                                                                                  p ∈ XC →
                                                                                                                    ∃! z :
                                                                                                                      EuclideanSpace ℝ
                                                                                                                        (Fin 2),
                                                                                                                      z ∈ Xnew ∧
                                                                                                                        charge z =
                                                                                                                          p) ∧
                                                                                                                  (∀ z :
                                                                                                                    EuclideanSpace ℝ
                                                                                                                      (Fin 2),
                                                                                                                    z ∈ Xnew →
                                                                                                                      z ∉ Bad ∧
                                                                                                                        z ∉
                                                                                                                          (K.points :
                                                                                                                            Set
                                                                                                                              (EuclideanSpace ℝ
                                                                                                                                (Fin 2))) ∧
                                                                                                                          ∃ j : ℕ,
                                                                                                                            ∃ hj :
                                                                                                                              j + 1 <
                                                                                                                                Eprime.vertices.length,
                                                                                                                              z ∈
                                                                                                                                  openSegment ℝ
                                                                                                                                    Eprime.vertices[j]
                                                                                                                                    Eprime.vertices[j + 1] ∧
                                                                                                                                ∃! t :
                                                                                                                                  EuclideanSpace ℝ
                                                                                                                                      (Fin 2) ×
                                                                                                                                    EuclideanSpace ℝ
                                                                                                                                      (Fin 2),
                                                                                                                                  t ∈ K.segments ∧
                                                                                                                                    z ∈
                                                                                                                                      openSegment ℝ
                                                                                                                                        t.1 t.2 ∧
                                                                                                                                      ¬ ∃ c : ℝ,
                                                                                                                                        t.2 - t.1 =
                                                                                                                                          c •
                                                                                                                                            (Eprime.vertices[j + 1] -
                                                                                                                                              Eprime.vertices[j])) := by
-- BODY
  sorry
