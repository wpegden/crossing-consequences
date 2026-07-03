import Tablet.PolygonalReplacementLocalDiskFillingData
import Tablet.EndpointFixedPolygonalDiskFilling

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementLocalDiskFillings]
lemma PolygonalReplacementLocalDiskFillings {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D)
    (tubeChains : PolygonalReplacementTubeChainData G D controlDisks) :
    Nonempty (PolygonalReplacementLocalDiskFillingData G D controlDisks tubeChains) := by
-- BODY
  sorry
