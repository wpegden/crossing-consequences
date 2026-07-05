import Tablet.CyclicCurvePresentation
import Tablet.CyclicCurvePresentationIntersectionMultiplicity
import Tablet.CyclicFanMiddleSumEven
import Tablet.CyclicPresentationTriangleFanMiddleSumEven
import Tablet.CyclicPresentationTriangleGeneralPosition
import Tablet.CyclicPresentationRetainedSideSum
import Tablet.CyclicPresentationRetainedSideFanBridge
import Tablet.CyclicPresentationRetainedApexBasicAvoidance
import Tablet.PolygonalPathInGeneralPosition
import Tablet.TriangleBoundaryCyclicIntersectionMultiplicity
import Tablet.TriangleBoundaryEvenIntersections

open Classical
noncomputable section

-- [TABLET NODE: CyclicPresentationClosedPathEvenIntersections]
lemma CyclicPresentationClosedPathEvenIntersections
    (J : SimpleClosedPolygonalCurve) (Γ : PolygonalPath)
    (K : FinitePolygonalSet)
    (hΓ : Γ.source = Γ.target)
    (hgp : PolygonalPathInGeneralPosition Γ K)
    (R : CyclicCurvePresentation J K) :
    Even (CyclicCurvePresentationIntersectionMultiplicity Γ R) := by
-- BODY
  rw [CyclicPresentationRetainedSideSum Γ R]
  obtain ⟨σ, hσ, hsum⟩ := CyclicPresentationRetainedSideFanBridge Γ hΓ R
  rw [hsum]
  obtain ⟨z, hzJ, hza, hbz, hside, hncol⟩ :=
    CyclicPresentationRetainedApexBasicAvoidance Γ R σ hσ
  sorry
