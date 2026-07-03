import Tablet.PolygonalReplacementTubeChainData
import Tablet.PolygonalReplacementBoundaryPointDataExists
import Tablet.PolygonalReplacementEdgeBoundaryEndpointDataExists
import Tablet.PolygonalReplacementResidualPieceData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementTubeChains]
lemma PolygonalReplacementTubeChains {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D) :
    Nonempty (PolygonalReplacementTubeChainData G D controlDisks) := by
-- BODY
  obtain ⟨boundaryPoints⟩ :=
    PolygonalReplacementBoundaryPointDataExists G D controlDisks
  obtain ⟨edgeBoundaryEndpoints⟩ :=
    PolygonalReplacementEdgeBoundaryEndpointDataExists G D controlDisks boundaryPoints
  let ResidualPieceDataType :=
    PolygonalReplacementResidualPieceData G D controlDisks boundaryPoints edgeBoundaryEndpoints
  sorry
