import Tablet.PolygonalArcEndpointGluedSegmentCertificates
import Tablet.PolygonalArcEndpointGluedSegmentTransfer
import Tablet.PolygonalArcFromEndpointGluedPieces
import Tablet.StraightSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixTerminalChain]
lemma EndpointSidePrefixTerminalChain
    (predecessor approach : PolygonalArc)
    (lastGate h terminalGate : EuclideanSpace ℝ (Fin 2)) :
    predecessor.target = lastGate →
      approach.source = lastGate →
        predecessor.carrier ∩ approach.carrier =
          ({lastGate} : Set (EuclideanSpace ℝ (Fin 2))) →
          approach.target = h →
            approach.carrier ∩ segment ℝ h terminalGate =
              ({h} : Set (EuclideanSpace ℝ (Fin 2))) →
              Disjoint predecessor.carrier (segment ℝ h terminalGate) →
                h ≠ terminalGate →
                  ∃ terminalSegment chain : PolygonalArc,
                    terminalSegment.source = h ∧
                      terminalSegment.target = terminalGate ∧
                        terminalSegment.carrier = segment ℝ h terminalGate ∧
                          terminalSegment.relativeInterior =
                            openSegment ℝ h terminalGate ∧
                            approach.carrier ∩ terminalSegment.carrier =
                              ({h} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                              Disjoint predecessor.carrier terminalSegment.carrier ∧
                                chain.vertices =
                                  PolygonalArcEndpointGluedVertices
                                    [predecessor, approach, terminalSegment] ∧
                                  chain.source = predecessor.source ∧
                                    chain.target = terminalGate ∧
                                      chain.carrier =
                                        predecessor.carrier ∪ approach.carrier ∪
                                          terminalSegment.carrier ∧
                                        chain.relativeInterior =
                                          (predecessor.carrier ∪ approach.carrier ∪
                                              terminalSegment.carrier) \
                                            ({predecessor.source, terminalGate} :
                                              Set (EuclideanSpace ℝ (Fin 2))) ∧
                                          predecessor.relativeInterior ⊆
                                            chain.relativeInterior ∧
                                            approach.relativeInterior ⊆
                                              chain.relativeInterior ∧
                                              terminalSegment.relativeInterior ⊆
                                                chain.relativeInterior ∧
                                                ∀ piece : PolygonalArc,
                                                  piece ∈
                                                      [predecessor, approach,
                                                        terminalSegment] →
                                                    ∀ z m
                                                      (hm : m + 1 <
                                                        piece.vertices.length),
                                                      z ∈ openSegment ℝ
                                                          piece.vertices[m]
                                                          piece.vertices[m + 1] →
                                                        ∃ i : ℕ,
                                                          ∃ hi : i + 1 <
                                                              chain.vertices.length,
                                                            z ∈ openSegment ℝ
                                                                chain.vertices[i]
                                                                chain.vertices[i + 1] ∧
                                                              ∃ c : ℝ, c ≠ 0 ∧
                                                                chain.vertices[i + 1] -
                                                                    chain.vertices[i] =
                                                                  c •
                                                                    (piece.vertices[m + 1] -
                                                                      piece.vertices[m]) := by
-- BODY
  sorry
