import Tablet.BigonReroute
import Tablet.BigonRerouteOrderedBetaTailData
import Tablet.CrossingNumber
import Tablet.CrossingNumberAttained
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow
import Tablet.PolygonalArcCollarControlRadiiExistsBelow
import Tablet.PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones
import Tablet.PolygonalArcCollarMiddleForbiddenMarginsExists
import Tablet.PolygonalArcCollarMiddleSegmentDataExists
import Tablet.PolygonalArcEndpointIsolationExists
import Tablet.PolygonalArcSideStripAssembly
import Tablet.PolygonalSideStrips
import Tablet.PositiveSeparation
import Tablet.TerminalSectorAccess

open Classical
noncomputable section

-- [TABLET NODE: NoAdjacentMinimalDrawing]
lemma NoAdjacentMinimalDrawing {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G,
      D.crossingSet.card = CrossingNumber G ∧ D.adjacentEdgeCrossingCount = 0 := by
-- BODY
  sorry
