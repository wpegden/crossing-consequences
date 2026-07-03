import Tablet.PolygonalReplacementTubeChainData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementTubeChains]
lemma PolygonalReplacementTubeChains {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D) :
    Nonempty (PolygonalReplacementTubeChainData G D controlDisks) := by
-- BODY
  sorry
