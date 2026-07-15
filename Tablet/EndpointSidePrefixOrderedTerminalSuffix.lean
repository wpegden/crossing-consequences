import Tablet.PolygonalArcPointCutDataExists
import Tablet.PolygonalArcEndpointGluedVertices

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixOrderedTerminalSuffix]
lemma EndpointSidePrefixOrderedTerminalSuffix
    (Pq chain predecessor approach terminalSegment : PolygonalArc)
    (SelectedSide Vin : Set (EuclideanSpace ℝ (Fin 2)))
    (xClean : Finset (EuclideanSpace ℝ (Fin 2)))
    (q lastGate h terminalGate : EuclideanSpace ℝ (Fin 2)) :
    chain.source = predecessor.source →
      chain.target = terminalGate →
        terminalSegment.source = h →
          terminalSegment.target = terminalGate →
            terminalSegment.carrier = segment ℝ h terminalGate →
              chain.vertices =
                PolygonalArcEndpointGluedVertices
                  [predecessor, approach, terminalSegment] →
                chain.carrier =
                  predecessor.carrier ∪ approach.carrier ∪
                    terminalSegment.carrier →
                  predecessor.carrier ∩ approach.carrier =
                    ({lastGate} : Set (EuclideanSpace ℝ (Fin 2))) →
                    approach.carrier ∩ terminalSegment.carrier =
                      ({h} : Set (EuclideanSpace ℝ (Fin 2))) →
                      Disjoint predecessor.carrier terminalSegment.carrier →
                        Pq.target = q →
            q ∈ chain.carrier →
              q ≠ terminalGate →
                Pq.carrier ∩ chain.carrier =
                  ({q} : Set (EuclideanSpace ℝ (Fin 2))) →
                  predecessor.carrier ⊆ SelectedSide ∩ Vin →
                    approach.carrier ⊆ SelectedSide ∩ Vin →
                      predecessor.target = lastGate →
                        approach.source = lastGate →
                          approach.target = h →
                            segment ℝ h terminalGate ⊆
                              Vin ∪
                                ({terminalGate} :
                                  Set (EuclideanSpace ℝ (Fin 2))) →
                              openSegment ℝ h terminalGate ⊆ Vin →
                                Vin ⊆ SelectedSide →
                                  terminalGate ∉ SelectedSide →
                                    ∃ lastGate' h' :
                                        EuclideanSpace ℝ (Fin 2),
                                      ∃ suffix Cprev' approach' final' : PolygonalArc,
                                        lastGate' ∉ xClean ∧
                                          h' ∉ xClean ∧
                                            suffix.source = q ∧
                                              suffix.target = terminalGate ∧
                                                suffix.carrier =
                                                  Cprev'.carrier ∪
                                                    approach'.carrier ∪
                                                      final'.carrier ∧
                                                  ((q = chain.source ∧
                                                      suffix = chain) ∨
                                                    ∃ D :
                                                        PolygonalArcPointCutData chain q,
                                                      suffix = D.suffixArc) ∧
                                                    Cprev'.source = q ∧
                                                      Cprev'.target = lastGate' ∧
                                                        approach'.source = lastGate' ∧
                                                          approach'.target = h' ∧
                                                            final'.source = h' ∧
                                                              final'.target = terminalGate ∧
                                                                Cprev'.carrier ⊆
                                                                  SelectedSide ∩ Vin ∧
                                                                  approach'.carrier ⊆
                                                                    SelectedSide ∩ Vin ∧
                                                                    final'.carrier =
                                                                      segment ℝ h' terminalGate ∧
                                                                      final'.carrier ⊆
                                                                        Vin ∪
                                                                          ({terminalGate} :
                                                                            Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                        final'.relativeInterior ⊆ Vin ∧
                                                                          Cprev'.carrier ⊆ chain.carrier ∧
                                                                            approach'.carrier ⊆ chain.carrier ∧
                                                                              final'.carrier ⊆ chain.carrier ∧
                                                                        Pq.carrier ∩ Cprev'.carrier =
                                                                          ({q} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                          Disjoint Pq.carrier approach'.carrier ∧
                                                                            Disjoint Pq.carrier final'.carrier ∧
                                                                              Cprev'.carrier ∩ approach'.carrier =
                                                                                ({lastGate'} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                approach'.carrier ∩ final'.carrier =
                                                                                  ({h'} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                                                                  Disjoint Cprev'.carrier final'.carrier ∧
                                                                                    ∀ piece : PolygonalArc,
                                                                                      piece ∈ [Cprev', approach', final'] →
                                                                                        ∀ z i
                                                                                          (hi : i + 1 < chain.vertices.length),
                                                                                          z ∈ openSegment ℝ
                                                                                              chain.vertices[i]
                                                                                              chain.vertices[i + 1] →
                                                                                            z ∈ piece.carrier →
                                                                                              z ∉
                                                                                                ({q, lastGate', h', terminalGate} :
                                                                                                  Set (EuclideanSpace ℝ (Fin 2))) →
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
                                                                                                            (chain.vertices[i + 1] -
                                                                                                              chain.vertices[i]) := by
-- BODY
  sorry
