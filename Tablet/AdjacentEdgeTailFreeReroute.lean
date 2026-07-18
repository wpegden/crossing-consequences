import Tablet.ArcCrossingOldPrefixDisjointTail
import Tablet.BigonReroute
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArcReverse
import Tablet.PolygonalArcFiniteInteriorFirstPoint
import Tablet.PolygonalArcCollar
import Tablet.OrdinaryLabeledCrossingDiskFamilyExists
import Tablet.OrdinaryLabeledCrossingDiskFillingFamilyExists
import Tablet.OrdinaryCrossingLocalBranchSubstitution
import Tablet.PolygonalArcRetainedOpenSubsegmentSingleLift
import Tablet.OrdinaryCrossingLocalBranchSubstitutionDisjointDiskStability
import Tablet.OrdinaryCrossingLocalBranchDataThreePiecePrefixLift
import Tablet.OrdinaryCrossingLocalBranchDataThreePieceSuffixLift
import Tablet.OrdinaryLabeledCrossingDiskFiniteEdgeSubstitution
import Tablet.OrdinaryLabeledCrossingDiskWholeEdgeAssignmentLocalization
import Tablet.OrdinaryLabeledCrossingDiskCleanification
import Tablet.OrdinaryAdjacentEdgesFavorableTailFreeCandidate
import Tablet.OrdinaryAdjacentEdgesFavorableTailFreeTerminalRefinement
import Tablet.OrdinaryAdjacentEdgesProtectedTrimmedPresentation
import Tablet.OrdinaryAdjacentEdgesConcreteCollarGeometry
import Tablet.PlaneDrawingSelectedEdgeSourceCappedSectors
import Tablet.PlanarNonparallelHalfOpenTerminalTriangle
import Tablet.PlanarNonparallelTerminalCellChain
import Tablet.OrdinaryAdjacentEdgesTerminalCollarCompatibility
import Tablet.OrdinaryAdjacentEdgesSimultaneousBigonGeometryExists
import Tablet.OrdinaryAdjacentEdgesCleanificationConsequences

open Classical
noncomputable section

-- [TABLET NODE: AdjacentEdgeTailFreeReroute]
lemma AdjacentEdgeTailFreeReroute {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G)
    (alpha beta : G.edgeFinset) (u : V) :
    alpha ≠ beta →
      u ∈ alpha.1 →
        u ∈ beta.1 →
          (∃ x : EuclideanSpace ℝ (Fin 2),
            x ∈ D.crossingSet ∧
              x ∈ (D.edgeArc alpha).relativeInterior ∧
                x ∈ (D.edgeArc beta).relativeInterior) →
            ∃ D' : OrdinaryPolygonalDrawing G,
              D'.crossingSet.card < D.crossingSet.card := by
-- BODY
  sorry
