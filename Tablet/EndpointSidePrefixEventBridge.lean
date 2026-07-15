import Tablet.FinitePointLineAvoidance
import Tablet.FinitePolygonalSet
import Tablet.PolygonalArcOrderedBallCutData

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixEventBridge]
lemma EndpointSidePrefixEventBridge
    (Q : PolygonalArc)
    (SelectedSide H Bad : Set (EuclideanSpace ℝ (Fin 2)))
    (K : FinitePolygonalSet)
    (p : EuclideanSpace ℝ (Fin 2)) (radius : ℝ)
    (s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (D : PolygonalArcOrderedBallCutData Q p radius) :
    IsOpen SelectedSide →
      D.qminus ∈ SelectedSide →
      D.qplus ∈ SelectedSide →
      Convex ℝ (SelectedSide ∩ Metric.ball p radius) →
      K.carrier = H →
      (K.points : Set (EuclideanSpace ℝ (Fin 2))) ⊆ Bad →
      SelectedSide ∩ Bad =
        (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
      s ∈ K.segments →
      p ∈ openSegment ℝ s.1 s.2 →
      Metric.ball p radius ∩ H =
        Metric.ball p radius ∩ segment ℝ s.1 s.2 →
      ∃ (bridge : PolygonalArc) (rminus rplus : EuclideanSpace ℝ (Fin 2)),
        bridge.vertices = [D.qminus, rminus, rplus, D.qplus] ∧
          bridge.source = D.qminus ∧
          bridge.target = D.qplus ∧
          rminus ∈ SelectedSide ∩ Metric.ball p radius ∧
          rplus ∈ SelectedSide ∩ Metric.ball p radius ∧
          bridge.carrier =
            segment ℝ D.qminus rminus ∪
              segment ℝ rminus rplus ∪ segment ℝ rplus D.qplus ∧
          bridge.relativeInterior ⊆
            SelectedSide ∩ Metric.ball p radius ∧
          D.prefixArc.carrier ∩ bridge.carrier = {D.qminus} ∧
          bridge.carrier ∩ D.suffixArc.carrier = {D.qplus} ∧
          (bridge.relativeInterior ∩ H).Subsingleton ∧
          ∀ z, z ∈ bridge.relativeInterior → z ∈ H →
            ∃ j : ℕ, ∃ hj : j + 1 < bridge.vertices.length,
              z ∈ openSegment ℝ bridge.vertices[j] bridge.vertices[j + 1] ∧
                z ∈ openSegment ℝ s.1 s.2 ∧
                ¬ ∃ c : ℝ,
                  s.2 - s.1 =
                    c • (bridge.vertices[j + 1] - bridge.vertices[j]) := by
-- BODY
  sorry
