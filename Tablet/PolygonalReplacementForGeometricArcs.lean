import Tablet.GeometricArcDrawing
import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.PolygonalReplacementCrossingNumberFromLocalSum

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementForGeometricArcs]
lemma PolygonalReplacementForGeometricArcs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    ∃ D' : OrdinaryPolygonalDrawing G,
      D'.crossingSet.card ≤ D.localPairCount ∧
        CrossingNumber G ≤ D.localPairCount := by
-- BODY
  obtain ⟨D', hsum⟩ :
      ∃ D' : OrdinaryPolygonalDrawing G,
        D'.crossingSet.card ≤
          D.intersectionPoints.sum (fun p =>
            Nat.choose (((Finset.univ : Finset G.edgeFinset).filter
              (fun e => p ∈ D.edgeRelativeInterior e)).card) 2) := by
    sorry
  exact ⟨D', PolygonalReplacementCrossingNumberFromLocalSum G D D' hsum⟩
