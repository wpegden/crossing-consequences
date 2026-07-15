import Tablet.EndpointSidePrefixEventBridge
import Tablet.FinitePolygonalSet
import Tablet.PolygonalArcOrderedBallCutDataExists
import Tablet.PolygonalArcOrderedThreePieceSplice

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixOneEventSplice]
lemma EndpointSidePrefixOneEventSplice
    (Q : PolygonalArc)
    (SelectedSide H Bad Forbidden StartSector EndpointControl TerminalSet :
      Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (p : EuclideanSpace ℝ (Fin 2))
    (radius : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    IsOpen SelectedSide →
      Q.carrier ⊆
        SelectedSide ∪ ({Q.source} : Set (EuclideanSpace ℝ (Fin 2))) →
      Q.relativeInterior ⊆ SelectedSide →
      Q.relativeInterior ∩ Forbidden =
        (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
      SelectedSide ∩ Forbidden =
        (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
      K.carrier = H →
      (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
      SelectedSide ∩ Bad =
        (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
      Q.source ∈ EndpointControl →
      Q.target ∈ EndpointControl →
      (∃ hfirst : 0 + 1 < Q.vertices.length,
        segment ℝ Q.vertices[0] Q.vertices[1] ⊆
            StartSector ∪ ({Q.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          openSegment ℝ Q.vertices[0] Q.vertices[1] ⊆ StartSector ∧
          segment ℝ Q.vertices[0] Q.vertices[1] ⊆ EndpointControl) →
      TerminalSet ⊆ EndpointControl →
      Set.Finite (Q.carrier ∩ TerminalSet) →
      Disjoint (Metric.closedBall p radius) EndpointControl →
      0 < radius →
      Convex ℝ (SelectedSide ∩ Metric.ball p radius) →
      s ∈ K.segments →
      p ∈ openSegment ℝ s.1 s.2 →
      Metric.ball p radius ∩ H =
        Metric.ball p radius ∩ segment ℝ s.1 s.2 →
      ∃ Q' : PolygonalArc,
        Q'.source = Q.source ∧
          Q'.target = Q.target ∧
          Q'.carrier ⊆
            SelectedSide ∪
              ({Q'.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
          Q'.relativeInterior ⊆ SelectedSide ∧
          Q'.relativeInterior ∩ Forbidden =
            (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
          Set.Finite (Q'.carrier ∩ TerminalSet) ∧
          (∃ hfirst : 0 + 1 < Q'.vertices.length,
            segment ℝ Q'.vertices[0] Q'.vertices[1] ⊆
                StartSector ∪
                  ({Q'.source} : Set (EuclideanSpace ℝ (Fin 2))) ∧
              openSegment ℝ Q'.vertices[0] Q'.vertices[1] ⊆ StartSector ∧
              segment ℝ Q'.vertices[0] Q'.vertices[1] ⊆ EndpointControl) ∧
          (Q'.relativeInterior ∩ H ∩ Metric.ball p radius).Subsingleton ∧
          (∀ z, z ∈ Q'.relativeInterior → z ∈ H →
            z ∈ Metric.ball p radius →
              ∃ j : ℕ, ∃ hj : j + 1 < Q'.vertices.length,
                z ∈ openSegment ℝ Q'.vertices[j] Q'.vertices[j + 1] ∧
                  z ∈ openSegment ℝ s.1 s.2 ∧
                  ¬ ∃ c : ℝ,
                    s.2 - s.1 =
                      c • (Q'.vertices[j + 1] - Q'.vertices[j])) ∧
          Q'.carrier \ Metric.ball p radius ⊆
            Q.carrier \ Metric.ball p radius ∧
          (∀ z i (hi : i + 1 < Q.vertices.length),
            z ∈ openSegment ℝ Q.vertices[i] Q.vertices[i + 1] →
            z ∈ Q'.carrier →
            z ∉ Metric.closedBall p radius →
            ∃ j : ℕ, ∃ hj : j + 1 < Q'.vertices.length,
              z ∈ openSegment ℝ Q'.vertices[j] Q'.vertices[j + 1] ∧
                ∃ c : ℝ, c ≠ 0 ∧
                  Q'.vertices[j + 1] - Q'.vertices[j] =
                    c • (Q.vertices[i + 1] - Q.vertices[i])) ∧
          ((Q.carrier ∩ Metric.ball p radius = ∅ ∧ Q' = Q) ∨
            ∃ (D : PolygonalArcOrderedBallCutData Q p radius)
                (bridge : PolygonalArc)
                (rminus rplus : EuclideanSpace ℝ (Fin 2)),
              bridge.vertices = [D.qminus, rminus, rplus, D.qplus] ∧
                bridge.source = D.qminus ∧
                bridge.target = D.qplus ∧
                rminus ∈ SelectedSide ∩ Metric.ball p radius ∧
                rplus ∈ SelectedSide ∩ Metric.ball p radius ∧
                bridge.carrier =
                  segment ℝ D.qminus rminus ∪
                    segment ℝ rminus rplus ∪
                    segment ℝ rplus D.qplus ∧
                bridge.relativeInterior ⊆
                  SelectedSide ∩ Metric.ball p radius ∧
                D.prefixArc.carrier ∩ bridge.carrier = {D.qminus} ∧
                bridge.carrier ∩ D.suffixArc.carrier = {D.qplus} ∧
                Q'.vertices =
                  PolygonalArcEndpointGluedVertices
                    [D.prefixArc, bridge, D.suffixArc] ∧
                Q'.carrier =
                  D.prefixArc.carrier ∪ bridge.carrier ∪
                    D.suffixArc.carrier ∧
                (bridge.relativeInterior ∩ H).Subsingleton ∧
                ∀ z, z ∈ bridge.relativeInterior → z ∈ H →
                  ∃ j : ℕ, ∃ hj : j + 1 < bridge.vertices.length,
                    z ∈ openSegment ℝ
                        bridge.vertices[j] bridge.vertices[j + 1] ∧
                      z ∈ openSegment ℝ s.1 s.2 ∧
                      ¬ ∃ c : ℝ,
                        s.2 - s.1 =
                          c • (bridge.vertices[j + 1] -
                            bridge.vertices[j])) := by
-- BODY
  sorry
