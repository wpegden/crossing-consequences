import Tablet.PolygonalArcPointCutDataExists

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcFiniteFirstContactPrefix]
lemma PolygonalArcFiniteFirstContactPrefix
    (P T : PolygonalArc)
    (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    Set.Finite (P.carrier ∩ T.carrier) →
      P.target ∈ T.carrier →
        P.source ∉ T.carrier →
          ∃ q : EuclideanSpace ℝ (Fin 2),
              ∃ Pq : PolygonalArc,
                q ∈ P.carrier ∩ T.carrier ∧
                  q ≠ P.source ∧
                    Pq.source = P.source ∧
                      Pq.target = q ∧
                        Pq.carrier ⊆ P.carrier ∧
                          Pq.relativeInterior ⊆ P.relativeInterior ∧
                            Pq.carrier ∩ T.carrier =
                              ({q} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                              Pq.relativeInterior ∩ T.carrier =
                                (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                ((q = P.target ∧ Pq = P) ∨
                                  ∃ D : PolygonalArcPointCutData P q,
                                    Pq = D.prefixArc) ∧
                                  ∃ hfirstq : 0 + 1 < Pq.vertices.length,
                                    segment ℝ (Pq.vertices[0]'(by omega))
                                        (Pq.vertices[1]'(by omega)) ⊆
                                      segment ℝ
                                          (P.vertices[0]'(by
                                            have := P.length_ge_two
                                            omega))
                                          (P.vertices[1]'(by
                                            have := P.length_ge_two
                                            omega)) ∧
                                      openSegment ℝ (Pq.vertices[0]'(by omega))
                                          (Pq.vertices[1]'(by omega)) ⊆
                                        openSegment ℝ
                                          (P.vertices[0]'(by
                                            have := P.length_ge_two
                                            omega))
                                          (P.vertices[1]'(by
                                            have := P.length_ge_two
                                            omega)) ∧
                                      (∀ z i (hi : i + 1 < P.vertices.length),
                                        z ∈ openSegment ℝ
                                            P.vertices[i] P.vertices[i + 1] →
                                          z ∈ Pq.carrier →
                                            z ≠ q →
                                              ∃ j : ℕ,
                                                ∃ hj : j + 1 <
                                                    Pq.vertices.length,
                                                  z ∈ openSegment ℝ
                                                      Pq.vertices[j]
                                                      Pq.vertices[j + 1] ∧
                                                    ∃ c : ℝ, c ≠ 0 ∧
                                                      Pq.vertices[j + 1] -
                                                          Pq.vertices[j] =
                                                        c •
                                                          (P.vertices[i + 1] -
                                                            P.vertices[i])) ∧
                                        ∃ cut : EuclideanSpace ℝ (Fin 2),
                                          ∃ firstPiece remainder : PolygonalArc,
                                            cut ∉ X ∧
                                              cut ∈ Pq.relativeInterior ∧
                                              firstPiece.source = P.source ∧
                                                firstPiece.target = cut ∧
                                                  remainder.source = cut ∧
                                                    remainder.target = q ∧
                                                      Pq.carrier =
                                                        firstPiece.carrier ∪
                                                          remainder.carrier ∧
                                                        firstPiece.carrier ∩
                                                            remainder.carrier =
                                                          ({cut} :
                                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                          Disjoint firstPiece.carrier
                                                            T.carrier ∧
                                                            remainder.carrier ∩
                                                                T.carrier =
                                                              ({q} :
                                                                Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                              firstPiece.carrier ⊆
                                                                segment ℝ
                                                                  (P.vertices[0]'(by
                                                                    have := P.length_ge_two
                                                                    omega))
                                                                  (P.vertices[1]'(by
                                                                    have := P.length_ge_two
                                                                    omega)) ∧
                                                              firstPiece.relativeInterior ⊆
                                                                  openSegment ℝ
                                                                    (P.vertices[0]'(by
                                                                      have := P.length_ge_two
                                                                      omega))
                                                                    (P.vertices[1]'(by
                                                                      have := P.length_ge_two
                                                                      omega)) ∧
                                                                  firstPiece.relativeInterior ⊆
                                                                    Pq.relativeInterior ∧
                                                                    remainder.relativeInterior ⊆
                                                                      Pq.relativeInterior ∧
                                                                  ∀ piece : PolygonalArc,
                                                                    piece ∈
                                                                        [firstPiece,
                                                                          remainder] →
                                                                      ∀ z i
                                                                        (hi : i + 1 <
                                                                          P.vertices.length),
                                                                        z ∈ openSegment ℝ
                                                                            P.vertices[i]
                                                                            P.vertices[i + 1] →
                                                                          z ∈ piece.carrier →
                                                                            z ≠ cut →
                                                                              z ≠ q →
                                                                              ∃ j : ℕ,
                                                                                ∃ hj : j + 1 <
                                                                                    piece.vertices.length,
                                                                                  z ∈ openSegment ℝ
                                                                                      piece.vertices[j]
                                                                                      piece.vertices[j + 1] ∧
                                                                                    ∃ c : ℝ, c ≠ 0 ∧
                                                                                      piece.vertices[j + 1] -
                                                                                          piece.vertices[j] =
                                                                                        c •
                                                                                          (P.vertices[i + 1] -
                                                                                            P.vertices[i]) := by
-- BODY
  sorry
