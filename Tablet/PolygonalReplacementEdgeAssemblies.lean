import Tablet.PolygonalReplacementEdgeAssemblyData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementEdgeAssemblies]
lemma PolygonalReplacementEdgeAssemblies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D)
    (tubeChains : PolygonalReplacementTubeChainData G D controlDisks)
    (localDiskFillings :
      PolygonalReplacementLocalDiskFillingData G D controlDisks tubeChains) :
    Nonempty
      (PolygonalReplacementEdgeAssemblyData G D controlDisks tubeChains
        localDiskFillings) := by
-- BODY
  sorry
