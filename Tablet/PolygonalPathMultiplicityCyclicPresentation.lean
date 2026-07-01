import Tablet.CyclicCurvePresentation
import Tablet.CyclicCurvePresentationIntersectionMultiplicity
import Tablet.FinitePolygonalSet
import Tablet.PolygonalPath
import Tablet.PolygonalPathIntersectionMultiplicity
import Tablet.PolygonalPathInGeneralPosition

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathMultiplicityCyclicPresentation]
lemma PolygonalPathMultiplicityCyclicPresentation
    (J : SimpleClosedPolygonalCurve) (Γ : PolygonalPath)
    (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier)
    (hgp : PolygonalPathInGeneralPosition Γ K)
    (R : CyclicCurvePresentation J K) :
    PolygonalPathIntersectionMultiplicity Γ K =
      CyclicCurvePresentationIntersectionMultiplicity Γ R := by
-- BODY
  sorry
