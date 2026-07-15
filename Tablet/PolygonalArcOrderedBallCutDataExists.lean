import Tablet.PolygonalArcOrderedBallCutData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcOrderedBallCutDataExists]
lemma PolygonalArcOrderedBallCutDataExists
    (Q : PolygonalArc)
    (p : EuclideanSpace ℝ (Fin 2)) (radius : ℝ) :
    Q.source ∉ Metric.closedBall p radius →
      Q.target ∉ Metric.closedBall p radius →
      (Q.carrier ∩ Metric.ball p radius).Nonempty →
      Nonempty (PolygonalArcOrderedBallCutData Q p radius) := by
-- BODY
  sorry
