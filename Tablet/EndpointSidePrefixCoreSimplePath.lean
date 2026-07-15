import Tablet.PolygonalArc
import Tablet.PolygonalSideStrips
import Tablet.FinitePointLineAvoidance

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixCoreSimplePath]
lemma EndpointSidePrefixCoreSimplePath
    (Aarc predecessor approach : PolygonalArc)
    (S : PolygonalSideStrips Aarc)
    (SelectedSide StartSector Reserved :
      Set (EuclideanSpace ℝ (Fin 2)))
    (h terminalGate lastGate : EuclideanSpace ℝ (Fin 2)) :
    (SelectedSide = S.leftStrip ∨ SelectedSide = S.rightStrip) →
      IsOpen StartSector →
        Convex ℝ StartSector →
          StartSector ⊆ SelectedSide →
            Aarc.source ∈ closure StartSector →
              Aarc.source ∉ StartSector →
                predecessor.carrier ⊆ SelectedSide →
                  approach.carrier ⊆ SelectedSide →
                    predecessor.target = lastGate →
                      approach.source = lastGate →
                        predecessor.carrier ∩ approach.carrier =
                          ({lastGate} : Set (EuclideanSpace ℝ (Fin 2))) →
                          approach.target = h →
                            approach.carrier ∩ segment ℝ h terminalGate =
                              ({h} : Set (EuclideanSpace ℝ (Fin 2))) →
                              Disjoint predecessor.carrier
                                (segment ℝ h terminalGate) →
                                h ≠ terminalGate →
                                  openSegment ℝ h terminalGate ⊆ SelectedSide →
                                    SelectedSide ∩ Reserved =
                                      (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
      ∃ P : PolygonalArc,
        P.source = Aarc.source ∧
          P.target = predecessor.source ∧
            P.carrier ⊆
              SelectedSide ∪
                ({Aarc.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
              P.relativeInterior ⊆ SelectedSide ∧
                P.relativeInterior ∩ Reserved =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                Set.Finite
                  (P.carrier ∩
                    (predecessor.carrier ∪ approach.carrier ∪
                      segment ℝ h terminalGate)) ∧
                  P.vertices.Nodup ∧
                    (∀ ⦃i j : ℕ⦄,
                      (hi : i + 1 < P.vertices.length) →
                        (hj : j + 1 < P.vertices.length) →
                          i < j →
                            (segment ℝ P.vertices[i] P.vertices[i + 1] ∩
                                segment ℝ P.vertices[j] P.vertices[j + 1]) =
                              if j = i + 1 then {P.vertices[j]} else ∅) ∧
                      (∀ ⦃i k : ℕ⦄,
                        (hi : i + 1 < P.vertices.length) →
                          (hk : k < P.vertices.length) →
                            k ≠ i → k ≠ i + 1 →
                              P.vertices[k] ∉
                                openSegment ℝ
                                  P.vertices[i] P.vertices[i + 1]) ∧
                        ∃ hfirst : 0 + 1 < P.vertices.length,
                          segment ℝ P.vertices[0] P.vertices[1] ⊆
                              StartSector ∪
                                ({Aarc.source} :
                                  Set (EuclideanSpace ℝ (Fin 2))) ∧
                            openSegment ℝ P.vertices[0] P.vertices[1] ⊆
                              StartSector := by
-- BODY
  sorry
