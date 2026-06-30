import Tablet.GeometricArcDrawing
import Tablet.CrossingNumber
import Tablet.EndpointFixedPolygonalDiskFilling

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementForGeometricArcs]
lemma PolygonalReplacementForGeometricArcs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    ∃ D' : OrdinaryPolygonalDrawing G,
      D'.crossingSet.card ≤ D.localPairCount ∧
        CrossingNumber G ≤ D.localPairCount := by
-- BODY
  sorry
