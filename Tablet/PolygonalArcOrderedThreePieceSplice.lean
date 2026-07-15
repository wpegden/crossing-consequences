import Tablet.PolygonalArcFromEndpointGluedPieces
import Tablet.PolygonalArcOrderedBallCutData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcOrderedThreePieceSplice]
lemma PolygonalArcOrderedThreePieceSplice
    (Q bridge : PolygonalArc)
    (p : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (D : PolygonalArcOrderedBallCutData Q p radius) :
    bridge.source = D.qminus →
      bridge.target = D.qplus →
      bridge.relativeInterior ⊆ Metric.ball p radius →
      D.prefixArc.carrier ∩ bridge.carrier = {D.qminus} →
      bridge.carrier ∩ D.suffixArc.carrier = {D.qplus} →
      ∃ Q' : PolygonalArc,
        Q'.vertices =
            PolygonalArcEndpointGluedVertices
              [D.prefixArc, bridge, D.suffixArc] ∧
          Q'.source = Q.source ∧
          Q'.target = Q.target ∧
          Q'.carrier =
            D.prefixArc.carrier ∪ bridge.carrier ∪ D.suffixArc.carrier ∧
          Q'.relativeInterior =
            (D.prefixArc.carrier ∪ bridge.carrier ∪ D.suffixArc.carrier) \
              ({Q.source, Q.target} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          D.prefixArc.relativeInterior ⊆ Q'.relativeInterior ∧
          bridge.relativeInterior ⊆ Q'.relativeInterior ∧
          D.suffixArc.relativeInterior ⊆ Q'.relativeInterior ∧
          (∀ z m (hm : m + 1 < bridge.vertices.length),
            z ∈ openSegment ℝ bridge.vertices[m] bridge.vertices[m + 1] →
            ∃ j : ℕ, ∃ hj : j + 1 < Q'.vertices.length,
              z ∈ openSegment ℝ Q'.vertices[j] Q'.vertices[j + 1] ∧
                ∃ c : ℝ, c ≠ 0 ∧
                  Q'.vertices[j + 1] - Q'.vertices[j] =
                    c • (bridge.vertices[m + 1] - bridge.vertices[m])) ∧
          ∀ z i (hi : i + 1 < Q.vertices.length),
            z ∈ openSegment ℝ Q.vertices[i] Q.vertices[i + 1] →
            z ∈ Q'.carrier →
            z ∉ Metric.closedBall p radius →
            ∃ j : ℕ, ∃ hj : j + 1 < Q'.vertices.length,
              z ∈ openSegment ℝ Q'.vertices[j] Q'.vertices[j + 1] ∧
                ∃ c : ℝ, c ≠ 0 ∧
                  Q'.vertices[j + 1] - Q'.vertices[j] =
                    c • (Q.vertices[i + 1] - Q.vertices[i]) := by
-- BODY
  sorry
