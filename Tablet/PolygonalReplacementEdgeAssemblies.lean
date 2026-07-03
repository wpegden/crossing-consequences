import Tablet.PolygonalReplacementEdgeAssemblyData
import Tablet.PolygonalReplacementLocalPieceLists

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
  rcases PolygonalReplacementLocalPieceLists G D controlDisks tubeChains
      localDiskFillings with
    ⟨localPieces, localPieces_nonempty, localPiece_is_local,
      vertex_spoke_in_localPieces, tube_chain_in_localPieces,
      intersection_chain_in_localPieces⟩
  sorry
