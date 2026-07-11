# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| AffineInterpolationInteriorZeroParity | helper | proof | closed | - | - | Preamble |
| ArcCrossingAttachmentClearance | helper | proof | closed | - | Attachment clearance for finitely many pendant-arc crossings | PolygonalArcCarrierCompact, PolygonalPath |
| ArcCrossingEliminationInCollar | lemma | proof | open | - | Collar elimination of finitely many pendant-arc crossings | ArcCrossingAttachmentClearance, ArcCrossingLocalSideApproaches, FinitePolygonalSet, OpenConnectedComponentPolygonallyConnected, PolygonalArcCollar, PolygonalPathInGeneralPosition, PositiveSeparation |
| ArcCrossingLocalSideApproaches | helper | proof | closed | - | Local side approaches at a far crossing | PolygonalSideStrips |
| BigonCorridorSideCopy | lemma | proof | open | - | Finite-corridor side copy for a bigon | FinitePolygonalSet, PolygonalArc |
| BigonReroute | lemma | proof | open | - | Rerouting one side of a polygonal bigon | BigonCorridorSideCopy, EndpointSidePrefixAttachment, EndpointSidePrefixConstruction, FinitePolygonalSet, OrdinaryPolygonalDrawing, PolygonalArc, TerminalSectorAccess |
| CircleLineNoThreePoints | lemma | proof | closed | - | A line contains at most two points of one circle | Preamble |
| CircularArcEndpointSphereBranch | helper | proof | closed | - | Endpoint sphere cuts of an injective circular arc | Preamble |
| CircularArcInteriorSphereBranch | helper | proof | closed | - | Interior sphere cut of an injective circular arc | TwoCirclesIntersectionsAtMostTwo |
| CircularOrderedSamplesBasicChordControls | helper | proof | closed | - | Basic chord controls for ordered samples on one circle | CircleLineNoThreePoints, PolygonalArc |
| CircularOrderedSamplesNonadjacentChordInteriors | helper | proof | closed | - | Nonadjacent ordered circular chords have disjoint interiors | CircleLineNoThreePoints |
| ClosedPolygonalPathEvenIntersections | lemma | proof | closed | - | - | CyclicCurvePresentation, CyclicCurvePresentationIntersectionMultiplicity, CyclicPresentationClosedPathEvenIntersections, CyclicPresentationTriangleGeneralPosition, FinitePolygonalSet, FinitePolygonalSetCyclicCurvePresentation, PolygonalPathInGeneralPosition, PolygonalPathIntersectionMultiplicity, PolygonalPathMultiplicityCyclicPresentation, SimpleClosedPolygonalCurve, TriangleBoundaryCyclicIntersectionMultiplicity, TriangleBoundaryEvenIntersections |
| CollinearAdjacentSubsegmentsMeetAtEndpoint | helper | proof | closed | - | - | Preamble |
| CollinearSegmentChainUnion | helper | proof | closed | - | - | RealSegmentChainUnion |
| ComplementComponent | definition | definition | closed | - | - | Preamble |
| ComplementComponentAbsorbsConnectedSubset | helper | proof | closed | - | - | ComplementComponent |
| ComplementComponentDisjointUnionRight | helper | proof | closed | - | - | ComplementComponent |
| ComplementComponentNearestPointContactApproach | lemma | proof | closed | - | - | ComplementComponent |
| ComplementComponentsFiniteHitFamily | helper | proof | closed | - | - | ComplementComponentAbsorbsConnectedSubset |
| ComponentSegmentInOpenBall | helper | proof | closed | - | - | ComplementComponent |
| ConnectedEulerFormula | lemma | proof | open | - | - | DeleteNonbridgeMergesFaces, PlaneFaceData, PlaneTreeOneFace |
| ConnectedGraphVertexIncidentDart | lemma | proof | closed | - | - | Preamble |
| ConnectedPlanarEdgeBound | lemma | proof | open | - | - | ConnectedEulerFormula, FaceDegreeLowerBound, PlaneFaceData, PlaneFaceDataExists, SumFaceDegrees |
| ConnectedSubsetContainedInUniqueComplementComponent | lemma | proof | closed | - | - | ComplementComponent |
| CrossingFreeEdgeInteriorDisjoint | lemma | proof | closed | - | - | OrdinaryPolygonalDrawing |
| CrossingInjectionIntoBranchPairs | helper | proof | closed | - | Counting crossings by injected branch pairs | GeometricArcDrawing |
| CrossingLemma | theorem | proof | open | - | - | CrossingNumberAttained, InducedSubdrawingBridge, LinearCrossingInequality, NoAdjacentMinimalDrawing |
| CrossingNumber | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| CrossingNumberAttained | lemma | proof | open | - | Attainment of the ordinary crossing number | CrossingNumber, OrdinaryPolygonalDrawing |
| CurveLocalSideSeparation | definition | definition | closed | - | - | PolygonalSideStrips, SimpleClosedPolygonalCurve |
| CyclicCurvePresentation | definition | definition | closed | - | - | FinitePolygonalSet, SimpleClosedPolygonalCurve |
| CyclicCurvePresentationIntersectionMultiplicity | definition | definition | closed | - | - | CyclicCurvePresentation, PolygonalPath |
| CyclicFanMiddleSumEven | helper | proof | closed | - | - | Preamble |
| CyclicPresentationClosedPathEvenIntersections | lemma | proof | closed | - | - | CyclicCurvePresentation, CyclicCurvePresentationIntersectionMultiplicity, CyclicFanMiddleSumEven, CyclicPresentationRetainedApexBasicAvoidance, CyclicPresentationRetainedSideFanBridge, CyclicPresentationRetainedSideSum, CyclicPresentationTriangleFanMiddleSumEven, CyclicPresentationTriangleGeneralPosition, PolygonalPathInGeneralPosition, TriangleBoundaryCyclicIntersectionMultiplicity, TriangleBoundaryEvenIntersections |
| CyclicPresentationRetainedApexBasicAvoidance | helper | proof | closed | - | Retained-side apex with triangle general position | CyclicPresentationRetainedSideFanBridge, CyclicPresentationTriangleGeneralPosition, FinitePointLineAvoidance, PolygonalPathInGeneralPosition, TriangleSegmentNoOverlapIntersectionSubsingleton |
| CyclicPresentationRetainedSideFanBridge | helper | proof | closed | - | - | CyclicPresentationRetainedSideSum |
| CyclicPresentationRetainedSideSum | helper | proof | closed | - | - | CyclicCurvePresentationIntersectionMultiplicity |
| CyclicPresentationTriangleFanMiddleSumEven | helper | proof | closed | - | - | CyclicCurvePresentation, CyclicFanMiddleSumEven, CyclicPresentationTriangleGeneralPosition, TriangleBoundaryCyclicIntersectionMultiplicity, TriangleBoundaryEvenIntersections |
| CyclicPresentationTriangleGeneralPosition | definition | definition | closed | - | - | CyclicCurvePresentation |
| CyclicToggleWeightSumEven | helper | proof | closed | - | - | Preamble |
| DartSuccessorFromLocalClockwiseNext | lemma | proof | closed | - | - | Preamble |
| DartSuccessorPreservesFace | lemma | proof | closed | - | - | PlaneFaceData |
| DeleteEdgeInheritedFaceData | lemma | proof | closed | - | - | ComplementComponent, DeletedEdgeComplementComponents, DrawingFaceComponent, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImage, OrdinaryDrawingImageComplementOpen, OrdinaryPolygonalDrawing, PlaneDrawingDartSectorCompatibility, PlaneDrawingDartSectorData, PlaneFaceData, PolygonalArc, PolygonalArcCollar, PolygonalSideStrips |
| DeleteEdgeOldFaceMap | lemma | proof | closed | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, PlaneFaceData |
| DeleteNonbridgeMergesFaces | lemma | proof | open | - | - | DeleteEdgeInheritedFaceData, DeleteEdgeOldFaceMap, DrawingFaceComponent, FinitePolygonalPerturbation, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImageComplementOpen, PlaneFaceData, PolygonalArcCollar, PolygonalJordanSeparation |
| DeletedEdgeCandidateFaceSetBasic | lemma | proof | closed | - | - | DeletedEdgeDrawingImageComplementIdentity, DeletedEdgeLocalIncidentFaces, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PlaneFaceData, PolygonalArc, PolygonalSideStrips |
| DeletedEdgeCandidateFaceSetMaximal | lemma | proof | closed | - | - | DeletedEdgeCandidateFaceSetBasic, DeletedEdgePathAtomClassification, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImageComplementOpen |
| DeletedEdgeCandidateFacesComplete | lemma | proof | closed | - | - | DeletedEdgeCandidateFaceSetBasic, DeletedEdgeCandidateFaceSetMaximal, DeletedEdgeDrawingImageComplementIdentity, DeletedEdgePathAtomClassification, DrawingFaceComponent, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImageComplementOpen |
| DeletedEdgeCandidatePointUnique | lemma | proof | closed | - | - | DeletedEdgeDrawingImageComplementIdentity, PlaneFaceData |
| DeletedEdgeComplementComponents | lemma | proof | closed | - | - | ComplementComponent, DeletedEdgeCandidateFaceSetBasic, DeletedEdgeCandidateFaceSetMaximal, DeletedEdgeCandidateFacesComplete, DeletedEdgeCandidatePointUnique, DeletedEdgeDrawingImageComplementIdentity, DeletedEdgeLocalIncidentFaces, DrawingFaceComponent, FiniteAuxiliaryFaceQuotient, FinitePolygonalPerturbation, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImage, OrdinaryDrawingImageComplementOpen, OrdinaryPolygonalDrawing, PlaneFaceData, PolygonalArc, PolygonalArcCollar, PolygonalSideStrips |
| DeletedEdgeDrawingImageComplementIdentity | lemma | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalArc |
| DeletedEdgeLocalIncidentFaces | lemma | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PlaneFaceData, PolygonalArc |
| DeletedEdgePathAtomClassification | lemma | proof | closed | - | - | DeletedEdgeDrawingImageComplementIdentity, DeletedEdgeLocalIncidentFaces, FinitePolygonalPerturbation, OrdinaryDrawingImage, OrdinaryDrawingImageComplementOpen, OrdinaryPolygonalDrawing, PlaneFaceData, PolygonalPath, PolygonalPathCarrierConnected |
| DrawingFaceComponent | definition | definition | closed | - | - | ComplementComponent, OrdinaryDrawingImage |
| EndpointDiskAffineReduction | lemma | proof | closed | - | Affine reduction from a disk to the unit disk | EndpointUnitDiskLocalTransportArc |
| EndpointFixedPolygonalDiskFilling | lemma | proof | closed | - | Endpoint-fixed polygonal filling of a disk | EndpointDiskAffineReduction, EndpointUnitDiskWireConstruction, PolygonalArc |
| EndpointPairMultiplicitySimpleGraph | helper | proof | closed | - | - | Preamble |
| EndpointRectangularGoodHeights | helper | proof | closed | - | Generic middle heights for rectangular wires | PolygonalArc |
| EndpointRectangularWireReplacement | lemma | proof | closed | - | Two-segment wires in a rectangle | EndpointRectangularGoodHeights, PolygonalArc, StraightSegmentPolygonalArc |
| EndpointSidePrefixAttachment | definition | definition | closed | - | - | ComplementComponent, FinitePolygonalSet, PolygonalArc |
| EndpointSidePrefixConstruction | lemma | proof | open | - | Ordered endpoint side-prefix construction | EndpointSidePrefixAttachment, FinitePolygonalPerturbation, FinitePolygonalSet, IsolatedBranchComponentBypass, PolygonalArc, PolygonalArcCollar, PolygonalPathToPolygonalArc, PositiveSeparation, TerminalSectorAccess |
| EndpointUnitChordMultiplePointControl | lemma | proof | closed | - | Initial chord family in the unit disk | StraightSegmentPolygonalArc |
| EndpointUnitDiskAlternatingVertexList | definition | definition | closed | - | - | Preamble |
| EndpointUnitDiskAlternatingVertexListArc | helper | proof | closed | - | Alternating vertex list gives a polygonal arc | EndpointUnitDiskAlternatingVertexList, PolygonalArc |
| EndpointUnitDiskAlternatingVertexListEdgeEndpointRoles | helper | proof | closed | - | Endpoint roles in the alternating vertex list | EndpointUnitDiskAlternatingVertexList |
| EndpointUnitDiskAlternatingVertexListEdgeRoles | helper | proof | closed | - | Edge roles in an alternating vertex list | EndpointUnitDiskAlternatingVertexList |
| EndpointUnitDiskAlternatingVertexListNodup | helper | proof | closed | - | No repeated vertices in an alternating block list | EndpointUnitDiskAlternatingVertexList |
| EndpointUnitDiskAssemblyFromLocalReplacements | helper | proof | closed | - | Finite assembly from local multiple-point replacements | EndpointUnitChordMultiplePointControl, EndpointUnitDiskAlternatingVertexListArc, EndpointUnitDiskAlternatingVertexListEdgeEndpointRoles, EndpointUnitDiskAlternatingVertexListEdgeRoles, EndpointUnitDiskAlternatingVertexListNodup, EndpointUnitDiskChordCenterParameterList, EndpointUnitDiskChordEndpointParameters, EndpointUnitDiskChordGapCutDiskIntersections, EndpointUnitDiskChordSubsegmentUnitContainment, EndpointUnitDiskLocalPieceMeetsOnlyIncidentChord, EndpointUnitDiskLocalPiecesSameCenter, EndpointUnitDiskOrderedCutSeparation, EndpointUnitDiskOrderedGapDiskIntersections, EndpointUnitDiskTriplePointInChosenDisk, EndpointUnitMultiplePointDisks, PolygonalArcVertexMemCarrier |
| EndpointUnitDiskChordCenterParameterList | helper | proof | closed | - | Ordered parameters for disk centers on a chord | Preamble |
| EndpointUnitDiskChordEndpointParameters | helper | proof | closed | - | Chord parameters for local disk endpoints | Preamble |
| EndpointUnitDiskChordGapCutDiskIntersections | lemma | proof | closed | - | A chord gap meets a cut disk only at the permitted endpoint | Preamble |
| EndpointUnitDiskChordSubsegmentUnitContainment | helper | proof | closed | - | Unit-disk containment for chord subsegments | Preamble |
| EndpointUnitDiskLocalChordFrame | helper | proof | closed | - | Local chord frame for a multiple-point disk | Preamble |
| EndpointUnitDiskLocalConnectorSeparation | helper | proof | closed | - | Connector pieces are separated from each other and from the middle wires | Preamble |
| EndpointUnitDiskLocalFivePointVerticesAvoid | helper | proof | closed | - | Five monotone splice vertices avoid nonincident interiors | Preamble |
| EndpointUnitDiskLocalPieceMeetsOnlyIncidentChord | helper | proof | closed | - | A local replacement piece meets only incident chords | PolygonalArc |
| EndpointUnitDiskLocalPiecesSameCenter | helper | proof | closed | - | Intersecting local pieces come from the same disk | PolygonalArc |
| EndpointUnitDiskLocalReplacement | helper | proof | closed | - | Local replacement inside one multiple-point disk | EndpointRectangularWireReplacement, EndpointUnitChordMultiplePointControl, EndpointUnitDiskLocalChordFrame, EndpointUnitDiskLocalConnectorSeparation, EndpointUnitDiskLocalFivePointVerticesAvoid, EndpointUnitDiskLocalSpliceNoShared, EndpointUnitDiskLocalSpliceNoTripleUnique, EndpointUnitDiskLocalSpliceTransverse, EndpointUnitDiskLocalTransportWireFamily |
| EndpointUnitDiskLocalSpliceNoShared | helper | proof | closed | - | No shared segment after adjoining separated connectors | PolygonalArc |
| EndpointUnitDiskLocalSpliceNoTripleUnique | helper | proof | closed | - | No triple points and unique pair intersections after adjoining separated connectors | PolygonalArc |
| EndpointUnitDiskLocalSpliceTransverse | helper | proof | closed | - | Transversality after adjoining separated connectors | PolygonalArc |
| EndpointUnitDiskLocalTransportArc | helper | proof | closed | - | Transporting a polygonal arc through the local frame | PolygonalArc |
| EndpointUnitDiskLocalTransportWireFamily | helper | proof | closed | - | Transporting the rectangular wire family | EndpointUnitDiskLocalTransportArc |
| EndpointUnitDiskOrderedCutSeparation | helper | proof | closed | - | Ordered separation of two disk cuts on one chord | Preamble |
| EndpointUnitDiskOrderedGapDiskIntersections | helper | proof | closed | - | Ordered outside gap meets neighboring disks only at splice endpoints | Preamble |
| EndpointUnitDiskTriplePointInChosenDisk | helper | proof | closed | - | Triple chord points lie in their selected disk | Preamble |
| EndpointUnitDiskWireConstruction | lemma | proof | closed | - | Endpoint-fixed polygonal filling of the unit disk | EndpointRectangularWireReplacement, EndpointUnitDiskAssemblyFromLocalReplacements, EndpointUnitDiskLocalReplacement, EndpointUnitMultiplePointDisks |
| EndpointUnitMultiplePointDisks | lemma | proof | closed | - | Isolating the multiple chord-intersection points | EndpointUnitChordMultiplePointControl |
| EveryFaceIncidentDart | lemma | proof | closed | - | - | ComplementComponent, ComplementComponentNearestPointContactApproach, ConnectedGraphVertexIncidentDart, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryDrawingImageCompact, OrdinaryDrawingImageContactDichotomy, OrdinaryPolygonalDrawing, PlaneFaceData, PlaneFaceDataEdgeInteriorLocalSideIncidentFace, PlaneFaceDataVertexSectorIncidentFace, PolygonalArc, PolygonalSideStrips |
| FaceDegreeLowerBound | lemma | proof | closed | - | - | DartSuccessorPreservesFace, EveryFaceIncidentDart, PlaneFaceData |
| FinalVertexPolygonalScreening | helper | proof | closed | - | Final moving-vertex screening | FinitePointLineAvoidance, FinitePolygonalSet |
| FiniteAnchorListPolygonalScreening | helper | proof | closed | - | - | FinalVertexPolygonalScreening, SingleVertexPolygonalScreening |
| FiniteAuxiliaryFaceQuotient | helper | proof | closed | - | - | Preamble |
| FiniteConnectedIntersectionGrouping | helper | proof | closed | - | - | Preamble |
| FiniteCyclicAngleSuccessor | helper | proof | closed | - | - | Preamble |
| FiniteElementarySegmentCutParameterList | helper | proof | closed | - | Finite cut parameters on one elementary segment | Preamble |
| FinitePlanarClockwiseSuccessorSectors | helper | proof | closed | - | - | FiniteCyclicAngleSuccessor, PlanarClockwiseSweptTwoRayEndpointConesInSector, PlanarNormalizedAngleRepresentation, PlanarRot90ClockwiseWedgeRayPartition, PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition, PlanarRot90Norm, PlanarRot90Orthogonal, PlanarSlitDiskEndpointConesAvoidRay |
| FinitePointComplementBaseCase | helper | proof | closed | - | Finite point complement base case | ComplementComponent, FinitePointLineAvoidance, PolygonalPathCarrierConnected, PolygonalPathConstant, PolygonalPathExtendSegment, PolygonalPathSegment, PolygonallyPathConnected |
| FinitePointLineAvoidance | helper | proof | closed | - | Finite point-line avoidance in an open set | Preamble |
| FinitePolygonalPerturbation | lemma | proof | closed | - | - | FinalVertexPolygonalScreening, FiniteAnchorListPolygonalScreening, FinitePointLineAvoidance, FinitePolygonalSet, LocalSubdivisionWindowControl, PolygonalPath, PolygonalPathInGeneralPosition, ScreenedVertexListPolygonalPath, SingleVertexPolygonalScreening, SingletonPathInGeneralPosition |
| FinitePolygonalSet | definition | definition | closed | - | - | Preamble |
| FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo | helper | proof | closed | - | - | FinitePolygonalSet, SimpleClosedPolygonalCurve |
| FinitePolygonalSetComplementComponents | lemma | proof | closed | - | - | ComplementComponent, ComplementComponentAbsorbsConnectedSubset, ComplementComponentDisjointUnionRight, ComplementComponentsFiniteHitFamily, ConnectedSubsetContainedInUniqueComplementComponent, FinitePointComplementBaseCase, FinitePolygonalSet, FinitePolygonalSetElementaryComplexExists, FiniteStraightLineComplexComplementComponents, FiniteStraightLineComplexOneEdgeComplementComponents, OpenConnectedComponentPolygonallyConnected, PositiveSeparation |
| FinitePolygonalSetCyclicActualArcPieceOrderFacts | helper | proof | closed | - | - | FinitePolygonalSetCyclicActualNormalizedSourceCycle, FinitePolygonalSetCyclicActualStreamIntervalBlocks, FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton |
| FinitePolygonalSetCyclicActualNormalizedSourceCycle | helper | proof | closed | - | - | FinitePolygonalSetCyclicActualStreamEndpointContinuityBridge, FinitePolygonalSetCyclicGlobalPieceStreamEnumeration, FinitePolygonalSetCyclicGlobalSourceSeparation, FinitePolygonalSetCyclicSourceOccurrenceCollapse, FinitePolygonalSetCyclicUnnormalizedListedPointOccurrences |
| FinitePolygonalSetCyclicActualPieceCoverage | helper | proof | closed | - | - | FinitePolygonalSetCyclicActualNormalizedSourceCycle, FinitePolygonalSetCyclicActualStreamIntervalBlocks, FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton, FiniteSortedRealCutListCoversUnitInterval |
| FinitePolygonalSetCyclicActualPieceStreamBlockUnique | helper | proof | closed | - | - | FinitePolygonalSetCyclicActualPieceStreamCases |
| FinitePolygonalSetCyclicActualPieceStreamCases | helper | proof | closed | - | - | FinitePolygonalSetCyclicActualNormalizedSourceCycle, FinitePolygonalSetCyclicActualStreamEndpointContinuityBridge, FinitePolygonalSetCyclicActualStreamIntervalBlocks, FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton, FinitePolygonalSetCyclicGlobalSourceSeparation, FiniteSortedRealCutListCoversUnitInterval |
| FinitePolygonalSetCyclicActualStreamAdjacencyBridge | helper | proof | closed | - | Actual stream adjacency bridge | FinitePolygonalSetCyclicGlobalPieceStreamTransitionStep |
| FinitePolygonalSetCyclicActualStreamEndpointContinuityBridge | helper | proof | closed | - | Actual stream endpoint-continuity bridge | FinitePolygonalSetCyclicActualStreamAdjacencyBridge |
| FinitePolygonalSetCyclicActualStreamIntervalBlocks | helper | proof | closed | - | - | FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo, FinitePolygonalSetCyclicFilteredStreamIntervals, FinitePolygonalSetCyclicNormalizedSourceSuccessorOrder |
| FinitePolygonalSetCyclicAdjacentPieceCarriersMeetAtJunction | helper | proof | closed | - | - | CollinearAdjacentSubsegmentsMeetAtEndpoint, FinitePolygonalSetCyclicTraversalCuts |
| FinitePolygonalSetCyclicAdjacentPiecesSameListedSegment | helper | proof | closed | - | - | FinitePolygonalSetCyclicTraversalCuts |
| FinitePolygonalSetCyclicArcCarrierContainedInListedSegment | helper | proof | closed | - | - | FinitePolygonalSetCyclicAdjacentPiecesSameListedSegment, FinitePolygonalSetCyclicOrderedPieceContainedInListedSegment |
| FinitePolygonalSetCyclicArcCarrierInteriorBasics | helper | proof | closed | - | - | FinitePolygonalSetCyclicTraversalCuts |
| FinitePolygonalSetCyclicArcInteriorsDisjointOfPieceIntersectionsListed | helper | proof | closed | - | - | FinitePolygonalSet |
| FinitePolygonalSetCyclicCurvePresentation | lemma | proof | closed | - | - | CyclicCurvePresentation, FinitePolygonalSet, FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo, FinitePolygonalSetCyclicSuccessorOrder, FinitePolygonalSetCyclicSuccessorPiecesContained, FinitePolygonalSetListedSegmentsCoveredByCyclicPieces, FinitePolygonalSetOpenIntersectionPartition, PolygonalArc, SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicElementarySegmentCutList | helper | proof | closed | - | Elementary segment cut list for a cyclic curve | FiniteElementarySegmentCutParameterList, FinitePolygonalSet, SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicElementarySegmentOccurrenceFamily | helper | proof | closed | - | Elementary segment occurrence family | FinitePolygonalSetCyclicElementarySegmentCutList |
| FinitePolygonalSetCyclicFilteredStreamIntervals | helper | proof | closed | - | - | Preamble |
| FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton | helper | proof | closed | - | Global elementary piece skeleton | FinitePolygonalSetCyclicElementarySegmentOccurrenceFamily, SimpleClosedPolygonalCurveEdgeArcTraversalList |
| FinitePolygonalSetCyclicGlobalPieceStreamEnumeration | helper | proof | closed | - | Global piece stream enumeration | FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton |
| FinitePolygonalSetCyclicGlobalPieceStreamTransitionStep | helper | proof | closed | - | Cyclic transition step for global pieces | FinitePolygonalSetCyclicGlobalPieceStreamEnumeration, FiniteSortedRealCutListEndpointEntries |
| FinitePolygonalSetCyclicGlobalSourceSeparation | helper | proof | closed | - | - | FinitePolygonalSetCyclicPieceSourceNotArcTarget, FinitePolygonalSetCyclicSameEdgeArcSourceSeparation |
| FinitePolygonalSetCyclicListedPointOnElementarySegment | helper | proof | closed | - | - | FinitePolygonalSet, SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicNonadjacentActualPiecesDisjoint | helper | proof | closed | - | - | SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicNonadjacentEdgeArcPiecesDisjoint | helper | proof | closed | - | - | FinitePolygonalSetCyclicTraversalCuts |
| FinitePolygonalSetCyclicNormalizedSourceSuccessorOrder | helper | proof | closed | - | - | FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo |
| FinitePolygonalSetCyclicOrderedPieceContainedInListedSegment | helper | proof | closed | - | - | FinitePolygonalSetCyclicOrderedPieceCoveredByListedSegments |
| FinitePolygonalSetCyclicOrderedPieceCoveredByListedSegments | helper | proof | closed | - | - | FinitePolygonalSetCyclicPieceFiniteDeletionDense |
| FinitePolygonalSetCyclicPieceFiniteDeletionDense | helper | proof | closed | - | - | FinitePolygonalSetCyclicTraversalCuts, SegmentFiniteSetComplementDense |
| FinitePolygonalSetCyclicPieceSourceNotArcTarget | helper | proof | closed | - | - | FinitePolygonalSetCyclicPieceSourceNotSegmentTarget |
| FinitePolygonalSetCyclicPieceSourceNotSegmentTarget | helper | proof | closed | - | - | SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicResidualEndpointTouch | helper | proof | closed | - | - | SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicSameArcSeparatedActualPiecesDisjoint | helper | proof | closed | - | - | SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicSameArcSeparatedSegmentPiecesDisjoint | helper | proof | closed | - | - | FinitePolygonalSetCyclicTraversalCuts |
| FinitePolygonalSetCyclicSameEdgeArcSourceSeparation | helper | proof | closed | - | - | FinitePolygonalSetCyclicPieceSourceNotSegmentTarget, FinitePolygonalSetCyclicSameElementarySegmentSourceSeparation |
| FinitePolygonalSetCyclicSameElementarySegmentSourceSeparation | helper | proof | closed | - | - | SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicSourceOccurrenceCollapse | helper | proof | closed | - | - | FinitePolygonalSet |
| FinitePolygonalSetCyclicStreamPredecessorUnlistedInBlock | helper | proof | closed | - | - | Preamble |
| FinitePolygonalSetCyclicSuccessorOrder | helper | proof | closed | - | - | FiniteElementarySegmentCutParameterList, FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo, FinitePolygonalSetCyclicActualArcPieceOrderFacts, FinitePolygonalSetCyclicActualNormalizedSourceCycle, FinitePolygonalSetCyclicActualPieceCoverage, FinitePolygonalSetCyclicActualPieceStreamBlockUnique, FinitePolygonalSetCyclicActualPieceStreamCases, FinitePolygonalSetCyclicActualStreamAdjacencyBridge, FinitePolygonalSetCyclicActualStreamEndpointContinuityBridge, FinitePolygonalSetCyclicActualStreamIntervalBlocks, FinitePolygonalSetCyclicArcCarrierInteriorBasics, FinitePolygonalSetCyclicArcInteriorsDisjointOfPieceIntersectionsListed, FinitePolygonalSetCyclicElementarySegmentCutList, FinitePolygonalSetCyclicElementarySegmentOccurrenceFamily, FinitePolygonalSetCyclicFilteredStreamIntervals, FinitePolygonalSetCyclicGlobalElementaryPieceSkeleton, FinitePolygonalSetCyclicGlobalPieceStreamEnumeration, FinitePolygonalSetCyclicGlobalPieceStreamTransitionStep, FinitePolygonalSetCyclicGlobalSourceSeparation, FinitePolygonalSetCyclicListedPointOnElementarySegment, FinitePolygonalSetCyclicNonadjacentActualPiecesDisjoint, FinitePolygonalSetCyclicNormalizedSourceSuccessorOrder, FinitePolygonalSetCyclicPieceSourceNotSegmentTarget, FinitePolygonalSetCyclicResidualEndpointTouch, FinitePolygonalSetCyclicSameArcSeparatedActualPiecesDisjoint, FinitePolygonalSetCyclicSameElementarySegmentSourceSeparation, FinitePolygonalSetCyclicSourceOccurrenceCollapse, FinitePolygonalSetCyclicStreamPredecessorUnlistedInBlock, FinitePolygonalSetCyclicTraversalCuts, FinitePolygonalSetCyclicUnnormalizedListedPointOccurrences, SimpleClosedPolygonalCurveEdgeArcTraversalList |
| FinitePolygonalSetCyclicSuccessorPiecesContained | helper | proof | closed | - | - | CollinearSegmentChainUnion, FinitePolygonalSetCyclicAdjacentPieceCarriersMeetAtJunction, FinitePolygonalSetCyclicAdjacentPiecesSameListedSegment, FinitePolygonalSetCyclicArcCarrierContainedInListedSegment, FinitePolygonalSetCyclicNonadjacentEdgeArcPiecesDisjoint, FinitePolygonalSetCyclicOrderedPieceContainedInListedSegment, FinitePolygonalSetCyclicOrderedPieceCoveredByListedSegments, FinitePolygonalSetCyclicSameArcSeparatedSegmentPiecesDisjoint, FinitePolygonalSetCyclicSuccessorOrder |
| FinitePolygonalSetCyclicTraversalCuts | definition | definition | closed | - | - | FinitePolygonalSet, SimpleClosedPolygonalCurve |
| FinitePolygonalSetCyclicUnnormalizedListedPointOccurrences | helper | proof | closed | - | - | FinitePolygonalSetCyclicListedPointOnElementarySegment, FiniteSortedRealCutListEndpointEntries |
| FinitePolygonalSetElementaryComplex | definition | definition | closed | - | - | FinitePolygonalSet |
| FinitePolygonalSetElementaryComplexExists | helper | proof | closed | - | - | CollinearAdjacentSubsegmentsMeetAtEndpoint, FiniteElementarySegmentCutParameterList, FinitePolygonalSetElementaryComplex, FiniteSortedRealCutListCoversUnitInterval |
| FinitePolygonalSetListedSegmentsCoveredByCyclicPieces | helper | proof | closed | - | - | FinitePolygonalSetCyclicSuccessorPiecesContained, SegmentFiniteSetComplementDense |
| FinitePolygonalSetOpenIntersectionPartition | helper | proof | closed | - | - | FinitePolygonalSetListedSegmentsCoveredByCyclicPieces |
| FiniteSortedRealCutListCoversUnitInterval | helper | proof | closed | - | - | FiniteSortedRealCutListEndpointEntries |
| FiniteSortedRealCutListEndpointEntries | helper | proof | closed | - | Endpoint entries of a sorted cut list | Preamble |
| FiniteStraightLineComplexCarrierCompact | lemma | proof | closed | - | - | Preamble |
| FiniteStraightLineComplexComplementComponents | helper | proof | closed | - | - | FinitePointComplementBaseCase |
| FiniteStraightLineComplexOneEdgeComplementComponents | helper | proof | closed | - | - | ComplementComponent, ComplementComponentAbsorbsConnectedSubset, ComplementComponentDisjointUnionRight, ComplementComponentsFiniteHitFamily, ConnectedSubsetContainedInUniqueComplementComponent, FiniteConnectedIntersectionGrouping, FiniteStraightLineComplexCarrierCompact, OneEdgeEndpointNonincidentFeatureSeparation, OneEdgeEndpointRadiusRefinement, OneEdgeEndpointSectorComplementPackage, OneEdgeGroupedLocalPieceHit, OneEdgeMiddleOpenSegmentNeighborhood, OneEdgeMiddleParametersFromEndpointRadii, OneEdgeMiddleRectangleEndpointBallOverlaps, OneEdgeMiddleRectangleSidePieces, OneEdgeOldComponentBookkeeping, OneEdgeRawLocalFiniteCover, OpenConnectedComponentPolygonallyConnected, PolygonalPathOrderedFirstHitPrefix, PositiveSeparation |
| GeometricArcCarrierCompact | helper | proof | closed | - | Compact nonempty geometric edge carriers | GeometricArcDrawing |
| GeometricArcCarrierEndpointOrInterior | helper | proof | closed | - | Carrier points are endpoints or relative-interior points | GeometricArcDrawing |
| GeometricArcDrawing | definition | definition | closed | - | - | Preamble |
| GeometricArcDrawingEdgeParametrization | helper | proof | closed | - | Uniform edge parametrization | GeometricArcDrawing |
| InducedSubdrawingBridge | lemma | proof | open | - | Induced vertex subdrawings | OrdinaryPolygonalDrawing |
| IsAffineLine | definition | definition | closed | - | - | Preamble |
| IsolatedBranchComponentBypass | lemma | proof | open | - | Same-component isolated-branch bypass | ComplementComponent, OpenConnectedComponentPolygonallyConnected, PolygonalArc, PolygonalPath, PolygonallyPathConnected |
| JordanComponentFrontiers | lemma | proof | open | - | - | ComplementComponent, JordanLocalSideData, SimpleClosedPolygonalCurveComplementOpen |
| JordanExteriorLocalSideUnbounded | lemma | proof | open | - | - | JordanLocalSideData |
| JordanGenericRayReachesLocalSide | lemma | proof | open | - | - | FinitePolygonalSet, JordanExteriorLocalSideUnbounded, JordanLocalSideData, PolygonalArc, PolygonalSideStrips, SimpleClosedCurveAsFinitePolygonalSet, SimpleClosedPolygonalCurve |
| JordanLocalSideConstruction | lemma | proof | open | - | - | FinitePolygonalSet, JordanLocalSideData, PolygonalArc, PolygonalSideStrips, PositiveSeparation, SimpleClosedPolygonalCurve |
| JordanLocalSideData | definition | definition | closed | - | - | FinitePolygonalSet, PolygonalSideStrips, SimpleClosedPolygonalCurve |
| JordanLocalSideDistinctComponents | lemma | proof | open | - | - | ClosedPolygonalPathEvenIntersections, ComplementComponent, FinitePolygonalPerturbation, FinitePolygonalSet, JordanLocalSideData, OpenConnectedComponentPolygonallyConnected, PolygonalArc, PolygonalPath, PolygonalPathInGeneralPosition, PolygonalPathIntersectionMultiplicity, PolygonalSideStrips, PolygonallyPathConnected, SimpleClosedCurveAsFinitePolygonalSet, SimpleClosedPolygonalCurve, SimpleClosedPolygonalCurveComplementOpen |
| JordanRayComponentClassification | lemma | proof | open | - | - | ComplementComponent, JordanExteriorLocalSideUnbounded, JordanGenericRayReachesLocalSide, JordanLocalSideData, JordanLocalSideDistinctComponents, JordanUnboundedComplementComponentUnique |
| JordanUnboundedComplementComponentUnique | lemma | proof | open | - | - | ComplementComponent, FinitePolygonalSet, SimpleClosedCurveAsFinitePolygonalSet |
| LineIncidences | definition | definition | closed | - | - | IsAffineLine |
| LinearCrossingInequality | lemma | proof | open | - | - | CrossingNumber, NoAdjacentMinimalDrawing, PlanarEdgeBound |
| LocalSubdivisionWindowControl | helper | proof | closed | - | - | PolygonalPath |
| NoAdjacentMinimalDrawing | lemma | proof | open | - | - | BigonReroute, CrossingNumber, CrossingNumberAttained, OrdinaryPolygonalDrawing, TerminalSectorAccess |
| OneEdgeEndpointGermPositiveRayDistinct | helper | proof | closed | - | - | Preamble |
| OneEdgeEndpointNonincidentFeatureSeparation | helper | proof | closed | - | - | PositiveSeparation |
| OneEdgeEndpointRadiusRefinement | helper | proof | closed | - | - | Preamble |
| OneEdgeEndpointSectorComplementPackage | helper | proof | closed | - | - | FinitePlanarClockwiseSuccessorSectors, OneEdgeEndpointGermPositiveRayDistinct, PlanarRot90CoefficientUniqueness |
| OneEdgeGroupedLocalPieceHit | helper | proof | closed | - | - | ComplementComponentAbsorbsConnectedSubset, PolygonalPathOrderedFirstHitPrefix, PolygonallyPathConnected |
| OneEdgeMiddleOpenSegmentNeighborhood | helper | proof | closed | - | - | Preamble |
| OneEdgeMiddleParametersFromEndpointRadii | helper | proof | closed | - | - | Preamble |
| OneEdgeMiddleRectangleEndpointBallOverlaps | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition, PlanarRot90Norm |
| OneEdgeMiddleRectangleSidePieces | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition, PlanarRot90Norm |
| OneEdgeOldComponentBookkeeping | helper | proof | closed | - | - | ComplementComponent, ComplementComponentAbsorbsConnectedSubset, ComplementComponentDisjointUnionRight, ConnectedSubsetContainedInUniqueComplementComponent |
| OneEdgeRawLocalFiniteCover | helper | proof | closed | - | - | ComplementComponentAbsorbsConnectedSubset |
| OpenConnectedComponentPolygonallyConnected | lemma | proof | closed | - | - | ComplementComponent, ComponentSegmentInOpenBall, PolygonalPath, PolygonalPathConstant, PolygonalPathExtendSegment, PolygonalPathSegment, PolygonallyPathConnected |
| OrdinaryDrawingImage | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| OrdinaryDrawingImageCompact | lemma | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalArc |
| OrdinaryDrawingImageComplementOpen | lemma | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryDrawingImageCompact, OrdinaryPolygonalDrawing, PolygonalArc |
| OrdinaryDrawingImageContactDichotomy | lemma | proof | closed | - | - | OrdinaryDrawingImage, PlaneFaceData |
| OrdinaryDrawingImageFinitePolygonalSet | lemma | proof | closed | - | - | FinitePolygonalSet, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalArc, PolygonalArcFinitePolygonalSet |
| OrdinaryDrawingImageWithoutEdge | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| OrdinaryDrawingSegmentDirectionsNotSamePositiveRay | helper | proof | closed | - | - | OrdinaryPolygonalDrawing, SegmentSameRayInitialSubsegment |
| OrdinaryPolygonalDrawing | definition | definition | closed | - | - | PolygonalArc |
| PendantArcComplementConnected | lemma | proof | open | - | - | ArcCrossingEliminationInCollar, FinitePolygonalPerturbation, FinitePolygonalSet, PolygonalArc, PolygonallyPathConnected |
| PlanarClockwiseSweptTwoRayEndpointConesInSector | helper | proof | closed | - | - | PlanarClockwiseTwoRayEndpointConesInSector, PlanarRot90LinearCombination, PlanarRot90Norm, PlanarRot90Orthogonal |
| PlanarClockwiseTwoRayEndpointConesInSector | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition, PlanarRot90LinearCombination, PlanarRot90Norm, PlanarRot90Orthogonal |
| PlanarEdgeBound | lemma | proof | open | - | - | ConnectedPlanarEdgeBound, OrdinaryPolygonalDrawing |
| PlanarNormalizedAngleRepresentation | helper | proof | closed | - | - | Preamble |
| PlanarRot90 | definition | definition | closed | - | - | Preamble |
| PlanarRot90AngleCoordinateDecomposition | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness |
| PlanarRot90ClockwiseWedgeAngleCriterion | helper | proof | closed | - | - | PlanarRot90AngleCoordinateDecomposition, PlanarRot90ClockwiseWedgeSignCriterion, PlanarRot90ClockwiseWedgeTauTrig |
| PlanarRot90ClockwiseWedgeRayPartition | helper | proof | closed | - | - | PlanarClockwiseSweptTwoRayEndpointConesInSector, PlanarNormalizedAngleRepresentation, PlanarRot90ClockwiseWedgeAngleCriterion, PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition, PlanarRot90Norm, PlanarRot90Orthogonal, PlanarSlitDiskEndpointConesAvoidRay |
| PlanarRot90ClockwiseWedgeSignCriterion | helper | proof | closed | - | - | Preamble |
| PlanarRot90ClockwiseWedgeTauTrig | helper | proof | closed | - | - | Preamble |
| PlanarRot90CoefficientUniqueness | helper | proof | closed | - | - | PlanarRot90Norm, PlanarRot90Orthogonal |
| PlanarRot90ConeAvoidsFiniteRays | helper | proof | closed | - | - | PlanarRot90ConeAvoidsRay |
| PlanarRot90ConeAvoidsRay | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition |
| PlanarRot90Decomposition | helper | proof | closed | - | - | PlanarRot90 |
| PlanarRot90LinearCombination | helper | proof | closed | - | - | PlanarRot90 |
| PlanarRot90Norm | helper | proof | closed | - | - | PlanarRot90 |
| PlanarRot90Orthogonal | helper | proof | closed | - | - | PlanarRot90 |
| PlanarRot90SameSideConesDisjoint | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition, PlanarRot90LinearCombination, PlanarRot90ScalarSameSideConesDisjoint |
| PlanarRot90ScalarSameSideConesDisjoint | helper | proof | closed | - | - | Preamble |
| PlanarSlitDiskEndpointConesAvoidRay | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90Decomposition, PlanarRot90Norm, PlanarRot90Orthogonal |
| PlaneDrawingDartArcData | definition | definition | closed | - | - | OrdinaryPolygonalDrawing, PolygonalArcReverse |
| PlaneDrawingDartArcDataExists | lemma | proof | closed | - | - | OrdinaryPolygonalDrawing, PlaneDrawingDartArcData, PolygonalArc, PolygonalArcReverse |
| PlaneDrawingDartArcEndpointAwaySeparation | lemma | proof | closed | - | - | OrdinaryDrawingImageWithoutEdge, OrdinaryPolygonalDrawing, PlaneDrawingDartArcData, PlaneDrawingSelectedEdgeAwayFromEndpointCompact, PolygonalArcCarrierCompact, PolygonalArcVertexMemCarrier, PositiveSeparation |
| PlaneDrawingDartCoherentSideStripsExist | lemma | proof | closed | - | - | OrdinaryDrawingImage, PlaneDrawingDartArcData, PlaneDrawingDartArcEndpointAwaySeparation, PlaneDrawingDartCoherentSideStripsForPair, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PolygonalArc, PolygonalArcCollar, PolygonalArcEndpointIsolationExists, PolygonalArcInitialEndpointLeftCone, PolygonalArcSideStripAssembly, PolygonalArcTerminalEndpointLeftCone, PolygonalSideStrips, PolygonalSideStripsReverseOfSameCarrier, PositiveSeparation |
| PlaneDrawingDartCoherentSideStripsForPair | helper | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryDrawingImageWithoutEdge, PlaneDrawingDartArcData, PlaneDrawingDartArcEndpointAwaySeparation, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PolygonalArc, PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow, PolygonalArcCollarControlRadiiExistsBelow, PolygonalArcCollarLocalSideData, PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones, PolygonalArcCollarMiddleForbiddenMarginsExists, PolygonalArcCollarMiddleSegmentDataExists, PolygonalArcCollarVertexLocalPieceData, PolygonalArcEndpointIsolation, PolygonalArcEndpointIsolationExists, PolygonalArcEndpointLeftHalfTubeSubsetLeftCones, PolygonalArcInitialEndpointDiskCappedTaperSideLabelling, PolygonalArcInitialEndpointLeftCone, PolygonalArcSideStripAssembly, PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling, PolygonalArcTerminalEndpointLeftCone, PolygonalSideStrips, PolygonalSideStripsReverseOfSameCarrier |
| PlaneDrawingDartCollarChoiceData | definition | definition | closed | - | - | OrdinaryDrawingImage, OrdinaryDrawingImageWithoutEdge, PlaneDrawingDartVertexSectorGeometry, PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcCollarLocalSideData, PolygonalArcEndpointIsolation, PolygonalArcInitialEndpointLeftCone, PolygonalArcSideStripAssembly, PolygonalArcTerminalEndpointLeftCone, PolygonalSideStrips |
| PlaneDrawingDartCollarChoiceDataExists | lemma | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryDrawingImageWithoutEdge, PlaneDrawingDartArcData, PlaneDrawingDartArcEndpointAwaySeparation, PlaneDrawingDartCoherentSideStripsExist, PlaneDrawingDartCollarChoiceData, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PlaneDrawingSelectedEdgeAwayFromEndpointCompact, PolygonalArc, PolygonalArcCarrierCompact, PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow, PolygonalArcCollarControlRadiiExistsBelow, PolygonalArcCollarLocalSideData, PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones, PolygonalArcCollarMiddleForbiddenMarginsExists, PolygonalArcCollarMiddleSegmentDataExists, PolygonalArcCollarVertexLocalPieceData, PolygonalArcEndpointIsolation, PolygonalArcEndpointIsolationExists, PolygonalArcEndpointLeftHalfTubeSubsetLeftCones, PolygonalArcInitialEndpointLeftCone, PolygonalArcOpenSegmentSubsetRelativeInterior, PolygonalArcSideStripAssembly, PolygonalArcTerminalEndpointLeftCone, PolygonalSideStrips, PolygonalSideStripsReverseOfSameCarrier, PositiveSeparation |
| PlaneDrawingDartFirstGermsForRadii | helper | proof | closed | - | - | PlaneDrawingDartArcData |
| PlaneDrawingDartGeometricClockwiseSectors | helper | proof | closed | - | - | CrossingFreeEdgeInteriorDisjoint, DartSuccessorFromLocalClockwiseNext, FinitePlanarClockwiseSuccessorSectors, OrdinaryDrawingSegmentDirectionsNotSamePositiveRay, PlanarClockwiseSweptTwoRayEndpointConesInSector, PlanarRot90Norm, PlanarRot90Orthogonal, PlanarSlitDiskEndpointConesAvoidRay, PlaneDrawingDartArcData, PlaneDrawingDartVertexLocalDiskIdentity, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PolygonalArcInitialEndpointLeftCone, PolygonalArcReverse, PolygonalArcTerminalEndpointLeftCone |
| PlaneDrawingDartLocalGeometryDataExists | lemma | proof | closed | - | - | PlaneDrawingDartSideStripsWithSectorWitnessesExist, PlaneDrawingDartVertexSectorGeometryExists |
| PlaneDrawingDartSectorCompatibility | lemma | proof | closed | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PlaneDrawingDartArcDataExists, PlaneDrawingDartLocalGeometryDataExists, PlaneDrawingDartSectorData, PolygonalArc, PolygonalArcSideStripAssembly, PolygonalSideStrips, PositiveSeparation |
| PlaneDrawingDartSectorData | definition | definition | closed | - | - | DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalSideStrips |
| PlaneDrawingDartSectorWitnessData | definition | definition | closed | - | - | OrdinaryDrawingImage, PlaneDrawingDartArcData, PlaneDrawingDartSideStripData, PlaneDrawingDartVertexStarData |
| PlaneDrawingDartSectorWitnessDataFromCollarChoices | lemma | proof | closed | - | - | PlaneDrawingDartCollarChoiceData, PlaneDrawingDartSectorWitnessData, PlaneDrawingDartSideStripData, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PolygonalArcCollarLocalSideData, PolygonalArcCollarVertexLocalPieceData, PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcInitialEndpointLeftCone, PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcTerminalEndpointLeftCone |
| PlaneDrawingDartSideStripData | definition | definition | closed | - | - | DrawingFaceComponent, OrdinaryDrawingImage, PlaneDrawingDartArcData, PlaneDrawingDartVertexStarData, PolygonalSideStrips |
| PlaneDrawingDartSideStripDataFromCollarChoices | lemma | proof | closed | - | - | ConnectedSubsetContainedInUniqueComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryDrawingImageWithoutEdge, PlaneDrawingDartArcData, PlaneDrawingDartCollarChoiceData, PlaneDrawingDartSideStripData, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PolygonalArc, PolygonalArcCollarLocalSideData, PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcInitialEndpointLeftCone, PolygonalArcOpenSegmentSubsetRelativeInterior, PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcTerminalEndpointLeftCone, PolygonalSideStrips |
| PlaneDrawingDartSideStripsWithSectorWitnessesExist | lemma | proof | closed | - | - | ConnectedSubsetContainedInUniqueComplementComponent, DrawingFaceComponent, OrdinaryDrawingImageWithoutEdge, PlaneDrawingDartArcData, PlaneDrawingDartCollarChoiceData, PlaneDrawingDartCollarChoiceDataExists, PlaneDrawingDartSectorWitnessData, PlaneDrawingDartSectorWitnessDataFromCollarChoices, PlaneDrawingDartSideStripData, PlaneDrawingDartSideStripDataFromCollarChoices, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PlaneDrawingSelectedEdgeAwayFromEndpointCompact, PolygonalArc, PolygonalArcCarrierCompact, PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow, PolygonalArcCollarControlRadiiExistsBelow, PolygonalArcCollarLocalSideData, PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones, PolygonalArcCollarMiddleForbiddenMarginsExists, PolygonalArcCollarMiddleSegmentDataExists, PolygonalArcCollarVertexLocalPieceData, PolygonalArcEndpointIsolationExists, PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcInitialEndpointLeftCone, PolygonalArcOpenSegmentSubsetRelativeInterior, PolygonalArcSideStripAssembly, PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcTerminalEndpointLeftCone, PolygonalSideStrips, PositiveSeparation |
| PlaneDrawingDartSourceEndpointRayCovers | helper | proof | closed | - | - | PlaneDrawingDartArcData, PolygonalArcSourceEndpointRayCover |
| PlaneDrawingDartUnitFirstGermsForRadii | lemma | proof | closed | - | - | PlaneDrawingDartArcData |
| PlaneDrawingDartVertexLocalDiskIdentity | helper | proof | closed | - | - | CrossingFreeEdgeInteriorDisjoint, OrdinaryDrawingImage, OrdinaryDrawingSegmentDirectionsNotSamePositiveRay, PlaneDrawingDartArcData, PlaneDrawingDartSourceEndpointRayCovers, PlaneDrawingDartUnitFirstGermsForRadii, PolygonalArc, PolygonalArcCarrierCompact, PositiveSeparation |
| PlaneDrawingDartVertexSectorGeometry | definition | definition | closed | - | - | OrdinaryDrawingImage, PlaneDrawingDartVertexStarData, PolygonalArcInitialEndpointLeftCone, PolygonalArcTerminalEndpointLeftCone |
| PlaneDrawingDartVertexSectorGeometryExists | lemma | proof | closed | - | - | CrossingFreeEdgeInteriorDisjoint, DartSuccessorFromLocalClockwiseNext, OrdinaryDrawingSegmentDirectionsNotSamePositiveRay, OrdinaryPolygonalDrawing, PlanarClockwiseSweptTwoRayEndpointConesInSector, PlanarSlitDiskEndpointConesAvoidRay, PlaneDrawingDartArcData, PlaneDrawingDartFirstGermsForRadii, PlaneDrawingDartGeometricClockwiseSectors, PlaneDrawingDartSourceEndpointRayCovers, PlaneDrawingDartUnitFirstGermsForRadii, PlaneDrawingDartVertexSectorGeometry, PlaneDrawingDartVertexStarData, PolygonalArc, PolygonalArcCarrierCompact, PolygonalArcReverse, PositiveSeparation |
| PlaneDrawingDartVertexStarData | definition | definition | closed | - | - | OrdinaryDrawingImage, PlaneDrawingDartArcData |
| PlaneDrawingEdgeArcSideStripsAvoidImage | lemma | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryDrawingImageWithoutEdge, OrdinaryPolygonalDrawing, PlaneDrawingSelectedEdgeAwayFromEndpointCompact, PlaneDrawingSelectedEdgeEndpointGermApertures, PolygonalArc, PolygonalArcSideStripsAvoidCompactWithEndpointConeCaps, PolygonalSideStrips |
| PlaneDrawingEndpointLocalGermCover | helper | proof | closed | - | - | CrossingFreeEdgeInteriorDisjoint, OrdinaryDrawingImageWithoutEdge, OrdinaryDrawingSegmentDirectionsNotSamePositiveRay, OrdinaryPolygonalDrawing, PolygonalArc, PolygonalArcCarrierCompact, PolygonalArcSourceEndpointRayCover, PolygonalArcTargetEndpointRayCover |
| PlaneDrawingSelectedEdgeAwayFromEndpointCompact | helper | proof | closed | - | - | CrossingFreeEdgeInteriorDisjoint, OrdinaryDrawingImageCompact, OrdinaryDrawingImageWithoutEdge, OrdinaryPolygonalDrawing, PolygonalArcCarrierCompact |
| PlaneDrawingSelectedEdgeEndpointGermApertures | helper | proof | closed | - | - | CrossingFreeEdgeInteriorDisjoint, OrdinaryDrawingImageWithoutEdge, PlanarRot90ConeAvoidsFiniteRays, PlaneDrawingEndpointLocalGermCover, PolygonalArcEndpointDiskCappedTaperChartTransport, PolygonalArcEndpointIsolation, PolygonalArcEndpointIsolationExists, PolygonalArcInitialEndpointCone, PolygonalArcInitialEndpointSegmentLength, PolygonalArcTerminalEndpointCone, PolygonalArcTerminalEndpointSegmentLength |
| PlaneFaceData | definition | definition | closed | - | - | DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalSideStrips |
| PlaneFaceDataEdgeInteriorLocalSideIncidentFace | lemma | proof | closed | - | - | PlaneFaceData |
| PlaneFaceDataExists | lemma | proof | closed | - | - | ComplementComponent, DrawingFaceComponent, FinitePolygonalSetComplementComponents, OrdinaryDrawingImage, OrdinaryDrawingImageFinitePolygonalSet, OrdinaryPolygonalDrawing, PlaneDrawingDartSectorCompatibility, PlaneDrawingDartSectorData, PlaneFaceData |
| PlaneFaceDataVertexSectorIncidentFace | lemma | proof | closed | - | - | ComplementComponentAbsorbsConnectedSubset, PlaneFaceData |
| PlaneTreeOneFace | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryDrawingImageCompact, OrdinaryPolygonalDrawing, PendantArcComplementConnected, PlaneFaceData, PolygonalArc, PolygonallyPathConnected |
| PolygonalArc | definition | definition | closed | - | - | Preamble |
| PolygonalArcAdjacentOutwardDirectionsNotSameRay | helper | proof | closed | - | Adjacent outward directions are not the same positive ray | PolygonalArc |
| PolygonalArcCappedCollarAssemblyExists | helper | proof | closed | - | - | PlanarRot90ConeAvoidsRay, PlanarRot90SameSideConesDisjoint, PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow, PolygonalArcCollarControlRadii, PolygonalArcCollarControlRadiiExistsBelow, PolygonalArcCollarLocalSideData, PolygonalArcCollarLocalSideDataExists, PolygonalArcCollarLocalSideDataExistsWithEndpointCaps, PolygonalArcCollarLocalTopologyDataExists, PolygonalArcCollarMiddleForbiddenMarginsExists, PolygonalArcCollarMiddleSegmentData, PolygonalArcCollarMiddleSegmentDataExists, PolygonalArcCollarVertexLocalPieceDataExists, PolygonalArcEndpointDiskCappedTaperChartTransport, PolygonalArcEndpointIsolation, PolygonalArcInitialEndpointCone, PolygonalArcInitialEndpointDiskCappedTaperSideLabelling, PolygonalArcInitialEndpointSegmentLength, PolygonalArcSideStripAssembly, PolygonalArcTerminalEndpointCone, PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling, PolygonalArcTerminalEndpointSegmentLength, PolygonalArcVertexNonincidentSegmentSeparation, PolygonalSideStrips, PositiveSeparation |
| PolygonalArcCarrierCompact | lemma | proof | closed | - | Compactness of polygonal arc carriers | PolygonalArc |
| PolygonalArcCollar | lemma | proof | closed | - | - | ComplementComponent, ConnectedSubsetContainedInUniqueComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PlaneDrawingEdgeArcSideStripsAvoidImage, PolygonalArc, PolygonalArcSideStripsAvoidCompact, PolygonalSideStrips, PositiveSeparation |
| PolygonalArcCollarCompatibleOrientedTubeData | definition | definition | closed | - | - | PolygonalArcCollarOrientedSeparatedTubeData |
| PolygonalArcCollarCompatibleOrientedTubeDataEndpointRefinement | helper | proof | closed | - | - | PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcEndpointIsolation, PositiveSeparation |
| PolygonalArcCollarCompatibleOrientedTubeDataExists | helper | proof | closed | - | Existence of compatible oriented middle tubes | PlanarRot90ConeAvoidsRay, PlanarRot90SameSideConesDisjoint, PolygonalArcAdjacentOutwardDirectionsNotSameRay, PolygonalArcCollarCompatibleOrientedTubeData, PositiveSeparation |
| PolygonalArcCollarCompatibleOrientedTubeDataExistsBelow | helper | proof | closed | - | - | PolygonalArcCollarCompatibleOrientedTubeDataEndpointRefinement, PolygonalArcCollarCompatibleOrientedTubeDataExists |
| PolygonalArcCollarControlRadii | definition | definition | closed | - | - | PolygonalArc |
| PolygonalArcCollarControlRadiiExists | helper | proof | closed | - | Existence of polygonal-arc collar control radii | PolygonalArcCollarControlRadii, PolygonalArcVertexNonincidentSegmentSeparation |
| PolygonalArcCollarControlRadiiExistsBelow | helper | proof | closed | - | - | PolygonalArcCollarControlRadiiExists, PolygonalArcEndpointIsolation, PolygonalArcVertexMemCarrier |
| PolygonalArcCollarLocalSideData | definition | definition | closed | - | - | PolygonalArcCollarOrientedSeparatedTubeData, PolygonalArcCollarVertexLocalPieceData |
| PolygonalArcCollarLocalSideDataExists | lemma | proof | closed | - | - | PolygonalArcCollarCompatibleOrientedTubeDataExists, PolygonalArcCollarLocalSideData, PolygonalArcCollarLocalTopologyDataExists, PolygonalArcCollarSeparatedTubeDataExists, PolygonalArcCollarVertexLocalPieceDataExists |
| PolygonalArcCollarLocalSideDataExistsWithEndpointCaps | helper | proof | closed | - | - | PolygonalArcCollarLocalSideDataExists, PolygonalArcCollarLocalSideDataOfLocalTopologyData, PolygonalArcCollarLocalTopologyDataExists, PolygonalArcCollarLocalTopologyDataWithEndpointCaps, PolygonalArcCollarVertexLocalPieceDataExists, PolygonalArcEndpointDiskCappedTaperChartTransport, PolygonalArcInitialEndpointCone, PolygonalArcInitialEndpointDiskCappedTaperSideLabelling, PolygonalArcInteriorIncomingFrameSignedHalfTubeSectorRouting, PolygonalArcInteriorOutgoingFrameSignedHalfTubeSectorRouting, PolygonalArcInteriorTwoRaySectorChartTransport, PolygonalArcOpenSegmentSubsetRelativeInterior, PolygonalArcTerminalEndpointCone, PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling |
| PolygonalArcCollarLocalSideDataExistsWithEndpointLeftCones | helper | proof | closed | - | - | PolygonalArcCollarLocalSideData, PolygonalArcCollarLocalSideDataOfLocalTopologyData, PolygonalArcCollarLocalTopologyDataWithEndpointCaps, PolygonalArcInitialEndpointCone, PolygonalArcInitialEndpointLeftCone, PolygonalArcReverse, PolygonalArcTerminalEndpointCone, PolygonalArcTerminalEndpointLeftCone |
| PolygonalArcCollarLocalSideDataOfLocalTopologyData | helper | proof | closed | - | - | PolygonalArcCollarLocalSideData, PolygonalArcCollarLocalTopologyData |
| PolygonalArcCollarLocalTopologyData | definition | definition | closed | - | - | PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcCollarVertexLocalPieceData |
| PolygonalArcCollarLocalTopologyDataExists | helper | proof | closed | - | - | PolygonalArcAdjacentOutwardDirectionsNotSameRay, PolygonalArcCollarLocalTopologyData, PolygonalArcEndpointDiskCappedTaperChartTransport, PolygonalArcEndpointDiskCappedTaperModel, PolygonalArcEndpointTaperedWedgeModel, PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcInitialEndpointDiskCappedTaperSideLabelling, PolygonalArcInteriorIncomingFramePositiveHalfTubeSectorRouting, PolygonalArcInteriorIncomingFrameSignedHalfTubeSectorRouting, PolygonalArcInteriorOutgoingFrameSignedHalfTubeSectorRouting, PolygonalArcInteriorTwoRaySectorChartTransport, PolygonalArcInteriorTwoRaySectorModel, PolygonalArcInteriorTwoRaySectorOrientationChoice, PolygonalArcInteriorVertexMemRelativeInterior, PolygonalArcOpenSegmentSubsetRelativeInterior, PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening, PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling |
| PolygonalArcCollarLocalTopologyDataWithEndpointCaps | helper | proof | closed | - | - | PolygonalArcCollarLocalTopologyDataExists, PolygonalArcCollarVertexLocalPieceDataExists, PolygonalArcInitialEndpointCone, PolygonalArcInitialEndpointLeftCone, PolygonalArcReverse, PolygonalArcTerminalEndpointCone, PolygonalArcTerminalEndpointLeftCone |
| PolygonalArcCollarMiddleForbiddenMargins | definition | definition | closed | - | - | PolygonalArcCollarMiddleSegmentData |
| PolygonalArcCollarMiddleForbiddenMarginsExists | helper | proof | closed | - | Existence of middle forbidden margins | PolygonalArcCollarMiddleForbiddenMargins, PositiveSeparation |
| PolygonalArcCollarMiddleSegmentData | definition | definition | closed | - | - | PolygonalArcCollarControlRadii |
| PolygonalArcCollarMiddleSegmentDataExists | helper | proof | closed | - | Existence of polygonal-arc collar middle segments | PolygonalArcCollarMiddleSegmentData |
| PolygonalArcCollarMiddleTubeData | definition | definition | closed | - | - | PolygonalArcCollarMiddleSegmentData |
| PolygonalArcCollarMiddleTubeDataExists | helper | proof | closed | - | - | PolygonalArcCollarMiddleTubeData |
| PolygonalArcCollarOrientedSeparatedTubeData | definition | definition | closed | - | - | PolygonalArcCollarSeparatedTubeData |
| PolygonalArcCollarSeparatedTubeData | definition | definition | closed | - | - | PolygonalArcCollarMiddleForbiddenMargins, PolygonalArcCollarMiddleTubeData |
| PolygonalArcCollarSeparatedTubeDataExists | helper | proof | closed | - | Existence of separated middle tubes | PolygonalArcCollarSeparatedTubeData |
| PolygonalArcCollarVertexLocalPieceData | definition | definition | closed | - | - | PolygonalArcCollarSeparatedTubeData |
| PolygonalArcCollarVertexLocalPieceDataExists | lemma | proof | closed | - | - | PolygonalArcCollarVertexLocalPieceData, PolygonalArcVertexMemCarrier |
| PolygonalArcCompactAvoidanceScale | lemma | proof | closed | - | Compact avoidance scale for polygonal arc carriers | PolygonalArcCarrierCompact, PositiveSeparation |
| PolygonalArcEndpointDiskCappedTaperChartTransport | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PolygonalArcEndpointDiskCappedTaperModel |
| PolygonalArcEndpointDiskCappedTaperModel | helper | proof | closed | - | - | Preamble |
| PolygonalArcEndpointGluedSegmentCertificates | helper | proof | closed | - | Segment certificates for endpoint-glued polygonal arcs | PolygonalArcEndpointGluedSegmentOccurrence |
| PolygonalArcEndpointGluedSegmentOccurrence | helper | proof | closed | - | Occurrence index for endpoint-glued segments | PolygonalArcEndpointGluedVertices |
| PolygonalArcEndpointGluedSegmentTransfer | helper | proof | closed | - | Segment transfer for endpoint-glued pieces | PolygonalArcEndpointGluedTailSegmentLift |
| PolygonalArcEndpointGluedTailSegmentLift | helper | proof | closed | - | Tail segments lift through an endpoint-glued head | PolygonalArcEndpointGluedVertices |
| PolygonalArcEndpointGluedVertices | definition | definition | closed | - | - | PolygonalArc |
| PolygonalArcEndpointGluedVerticesBasic | lemma | proof | closed | - | - | PolygonalArcEndpointGluedVertices |
| PolygonalArcEndpointIsolation | definition | definition | closed | - | - | PolygonalArc, PolygonalArcInitialEndpointSegmentLength, PolygonalArcTerminalEndpointSegmentLength |
| PolygonalArcEndpointIsolationExists | helper | proof | closed | - | - | PolygonalArcCarrierCompact, PolygonalArcCollarControlRadiiExists, PolygonalArcEndpointIsolation, PositiveSeparation |
| PolygonalArcEndpointLeftHalfTubeSubsetLeftCones | helper | proof | closed | - | - | PlanarRot90, PlanarRot90Norm, PlanarRot90Orthogonal, PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcEndpointIsolation, PolygonalArcInitialEndpointLeftCone, PolygonalArcInitialEndpointSegmentLength, PolygonalArcReverse, PolygonalArcTerminalEndpointLeftCone, PolygonalArcTerminalEndpointSegmentLength |
| PolygonalArcEndpointTaperedWedgeModel | helper | proof | closed | - | - | Preamble |
| PolygonalArcFinitePolygonalSet | lemma | proof | closed | - | - | FinitePolygonalSet, PolygonalArc |
| PolygonalArcFromCircularOrderedSamples | definition | definition | closed | - | - | CircularOrderedSamplesBasicChordControls, CircularOrderedSamplesNonadjacentChordInteriors |
| PolygonalArcFromConcatenatedPieces | helper | proof | closed | - | Concatenating checked polygonal pieces | PolygonalArc |
| PolygonalArcFromEndpointGluedPieces | helper | proof | closed | - | Endpoint-glued polygonal arc from certified pieces | PolygonalArcEndpointGluedSegmentTransfer, PolygonalArcEndpointGluedVerticesBasic, PolygonalArcFromConcatenatedPieces |
| PolygonalArcInitialEndpointCone | definition | definition | closed | - | - | PlanarRot90, PolygonalArc |
| PolygonalArcInitialEndpointDiskCappedTaperAttachmentStrengthening | helper | proof | closed | - | - | PolygonalArcInitialEndpointDiskCappedTaperSideLabelling |
| PolygonalArcInitialEndpointDiskCappedTaperSideLabelling | helper | proof | closed | - | - | PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcEndpointDiskCappedTaperChartTransport |
| PolygonalArcInitialEndpointLeftCone | definition | definition | closed | - | - | PlanarRot90, PolygonalArc |
| PolygonalArcInitialEndpointSegmentLength | definition | definition | closed | - | - | PolygonalArc |
| PolygonalArcInteriorIncomingFramePositiveHalfTubeSectorRouting | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90LinearCombination, PolygonalArcCollarCompatibleOrientedTubeData |
| PolygonalArcInteriorIncomingFrameSignedHalfTubeSectorRouting | helper | proof | closed | - | - | PolygonalArcInteriorIncomingFramePositiveHalfTubeSectorRouting, PolygonalArcInteriorTwoRaySectorChartTransport |
| PolygonalArcInteriorOutgoingFrameSignedHalfTubeSectorRouting | helper | proof | closed | - | - | PlanarRot90CoefficientUniqueness, PlanarRot90LinearCombination, PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcInteriorTwoRaySectorChartTransport |
| PolygonalArcInteriorTwoRaySectorChartTransport | helper | proof | closed | - | Transported interior two-ray sector | PlanarRot90CoefficientUniqueness, PolygonalArcInteriorTwoRaySectorModel, PolygonalArcInteriorTwoRaySectorOrientationChoice |
| PolygonalArcInteriorTwoRaySectorModel | helper | proof | closed | - | Coordinate two-ray sector model | Preamble |
| PolygonalArcInteriorTwoRaySectorOrientationChoice | helper | proof | closed | - | Two-ray orientation choice | PlanarRot90Decomposition, PlanarRot90LinearCombination, PlanarRot90Orthogonal |
| PolygonalArcInteriorVertexMemRelativeInterior | helper | proof | closed | - | - | PolygonalArc |
| PolygonalArcMiddleTubeBasicTopology | helper | proof | closed | - | - | PolygonalArcCollarOrientedSeparatedTubeData |
| PolygonalArcMiddleTubeWithoutRelativeInterior | helper | proof | closed | - | - | PolygonalArcCollarLocalSideData, PolygonalArcOpenSegmentSubsetRelativeInterior |
| PolygonalArcOpenSegmentSubsetRelativeInterior | helper | proof | closed | - | - | PolygonalArc |
| PolygonalArcReverse | definition | definition | closed | - | - | PolygonalArc |
| PolygonalArcSideStripAssembly | helper | proof | closed | - | - | PolygonalArcCollarLocalSideData, PolygonalArcMiddleTubeBasicTopology, PolygonalArcMiddleTubeWithoutRelativeInterior, PolygonalArcSideStripRelativeInteriorCoverage, PolygonalArcSideStripSetAlgebra, PolygonalSideStrips |
| PolygonalArcSideStripRelativeInteriorCoverage | helper | proof | closed | - | - | PolygonalArcCollarLocalSideData |
| PolygonalArcSideStripSetAlgebra | helper | proof | closed | - | - | PolygonalArcMiddleTubeWithoutRelativeInterior |
| PolygonalArcSideStripsAvoidCompact | lemma | proof | closed | - | - | PolygonalArcCollarControlRadiiExists, PolygonalArcCollarLocalSideDataExists, PolygonalArcCollarMiddleForbiddenMarginsExists, PolygonalArcCollarMiddleSegmentDataExists, PolygonalArcCollarMiddleTubeDataExists, PolygonalArcCompactAvoidanceScale, PolygonalArcSideStripAssembly |
| PolygonalArcSideStripsAvoidCompactWithEndpointConeCaps | helper | proof | closed | - | - | PolygonalArcCappedCollarAssemblyExists, PolygonalArcCompactAvoidanceScale, PolygonalArcEndpointIsolation, PolygonalArcInitialEndpointCone, PolygonalArcInitialEndpointSegmentLength, PolygonalArcTerminalEndpointCone, PolygonalArcTerminalEndpointSegmentLength |
| PolygonalArcSourceEndpointRayCover | helper | proof | closed | - | - | PolygonalArcEndpointIsolationExists |
| PolygonalArcTargetEndpointRayCover | helper | proof | closed | - | - | PolygonalArcEndpointIsolationExists |
| PolygonalArcTerminalEndpointCone | definition | definition | closed | - | - | PlanarRot90, PolygonalArc |
| PolygonalArcTerminalEndpointDiskCappedTaperAttachmentStrengthening | helper | proof | closed | - | - | PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling |
| PolygonalArcTerminalEndpointDiskCappedTaperSideLabelling | helper | proof | closed | - | - | PolygonalArcCollarCompatibleOrientedTubeData, PolygonalArcEndpointDiskCappedTaperChartTransport |
| PolygonalArcTerminalEndpointLeftCone | definition | definition | closed | - | - | PlanarRot90, PolygonalArc |
| PolygonalArcTerminalEndpointSegmentLength | definition | definition | closed | - | - | PolygonalArc |
| PolygonalArcVertexAvoidsNonincidentSegment | helper | proof | closed | - | - | PolygonalArc |
| PolygonalArcVertexMemCarrier | lemma | proof | closed | - | Vertices lie in the carrier of a polygonal arc | PolygonalArc |
| PolygonalArcVertexNonincidentSegmentSeparation | helper | proof | closed | - | - | PolygonalArcVertexAvoidsNonincidentSegment, PositiveSeparation |
| PolygonalJordanSeparation | lemma | proof | open | - | - | ComplementComponent, CurveLocalSideSeparation, JordanComponentFrontiers, JordanLocalSideConstruction, JordanLocalSideData, JordanRayComponentClassification, OpenConnectedComponentPolygonallyConnected, PolygonallyPathConnected, SimpleClosedPolygonalCurve, SimpleClosedPolygonalCurveComplementOpen |
| PolygonalPath | definition | definition | closed | - | - | Preamble |
| PolygonalPathCarrierConnected | helper | proof | closed | - | - | PolygonalPath |
| PolygonalPathConstant | helper | proof | closed | - | - | PolygonalPath |
| PolygonalPathExtendSegment | helper | proof | closed | - | - | PolygonalPath |
| PolygonalPathInGeneralPosition | definition | definition | closed | - | - | FinitePolygonalSet, PolygonalPath |
| PolygonalPathIntersectionMultiplicity | definition | definition | closed | - | - | FinitePolygonalSet, PolygonalPath |
| PolygonalPathMultiplicityCyclicPresentation | lemma | proof | closed | - | - | CyclicCurvePresentation, CyclicCurvePresentationIntersectionMultiplicity, FinitePolygonalSet, PolygonalPath, PolygonalPathInGeneralPosition, PolygonalPathIntersectionMultiplicity |
| PolygonalPathOrderedFirstHitPrefix | helper | proof | closed | - | - | PolygonalPath, StraightSegmentFirstHitPrefix |
| PolygonalPathSegment | helper | proof | closed | - | - | PolygonalPath |
| PolygonalPathToPolygonalArc | lemma | proof | open | - | Simple subarc of a polygonal path | PolygonalArc, PolygonalPath |
| PolygonalReplacementBoundaryPointData | definition | definition | closed | - | - | PolygonalReplacementControlDiskData |
| PolygonalReplacementBoundaryPointDataExists | helper | proof | closed | - | Finite control-boundary points on the original arcs | PolygonalReplacementBoundaryPointData |
| PolygonalReplacementBoundaryPointParametersExist | helper | proof | closed | - | Boundary points have unique owner-edge parameters | GeometricArcDrawingEdgeParametrization, PolygonalReplacementBoundaryPointData |
| PolygonalReplacementCircleOutsideNearSupportingCoordinate | helper | proof | closed | - | Normalized outside-side support for two circles | Preamble |
| PolygonalReplacementCircularEndpointChordPair | helper | proof | closed | - | Ordered circular endpoint chords | PolygonalReplacementCircularEndpointSupportingHalfspace, PolygonalReplacementCircularSourceRetainedHalfspacePoint, PolygonalReplacementCircularTargetRetainedHalfspacePoint, PolygonalReplacementResidualPieceEndpointParameterSeparation, PolygonalReplacementSourceEndpointControlDiskNeighborhood, PolygonalReplacementTargetEndpointControlDiskNeighborhood |
| PolygonalReplacementCircularEndpointSupportingHalfspace | helper | proof | closed | - | Supporting halfspace control for a circular endpoint chord | Preamble |
| PolygonalReplacementCircularMiddleSubarcFiniteSafeConvexCover | helper | proof | closed | - | Finite safe convex cover of a cropped circular middle subarc | PolygonalReplacementCircularMiddleSubarcSafeInTube |
| PolygonalReplacementCircularMiddleSubarcSafeInTube | helper | proof | closed | - | The cropped circular middle subarc is safe in its tube | PolygonalReplacementResidualOriginalPieceClosedBallContactOnlyEndpoint |
| PolygonalReplacementCircularMiddleSubarcSampledBySafeCover | helper | proof | closed | - | Sampling a cropped circular middle subarc by its safe cover | PolygonalReplacementCircularMiddleSubarcFiniteSafeConvexCover, PolygonalReplacementCompactIntervalOpenCoverStrictSample |
| PolygonalReplacementCircularResidualPieceChainInTube | helper | proof | closed | - | Circular residual pieces have tube-contained chains | PolygonalArcFromCircularOrderedSamples, PolygonalReplacementCircularEndpointChordPair, PolygonalReplacementCircularMiddleSubarcSampledBySafeCover, PolygonalReplacementCircularResidualPieceCircleData |
| PolygonalReplacementCircularResidualPieceCircleData | helper | proof | closed | - | Circular residual pieces lie on the displayed circle | PolygonalReplacementResidualPieceData |
| PolygonalReplacementCircularSourceEndpointCenterOrder | helper | proof | closed | - | Source endpoint center order on a circular residual piece | PolygonalReplacementCircularResidualPieceCircleData |
| PolygonalReplacementCircularSourceEndpointChordControl | helper | proof | closed | - | Source endpoint chord control for a circular residual piece | PolygonalReplacementCircularSourceEndpointChordControlFromHalfspace, PolygonalReplacementCircularSourceRetainedHalfspacePoint |
| PolygonalReplacementCircularSourceEndpointChordControlFromHalfspace | helper | proof | closed | - | Source endpoint chord control from a retained-side halfspace point | PolygonalReplacementCircularEndpointSupportingHalfspace, PolygonalReplacementSourceEndpointControlDiskNeighborhood |
| PolygonalReplacementCircularSourceRetainedHalfspacePoint | helper | proof | closed | - | Source retained halfspace point on a circular residual piece | PolygonalReplacementCircleOutsideNearSupportingCoordinate, PolygonalReplacementCircularSourceEndpointCenterOrder, PolygonalReplacementCircularSourceRetainedPoint |
| PolygonalReplacementCircularSourceRetainedPoint | helper | proof | closed | - | Nearby retained points after a circular source endpoint | PolygonalReplacementCircularResidualPieceCircleData |
| PolygonalReplacementCircularTargetEndpointCenterOrder | helper | proof | closed | - | Target endpoint center order on a circular residual piece | PolygonalReplacementCircularResidualPieceCircleData |
| PolygonalReplacementCircularTargetEndpointChordControl | helper | proof | closed | - | Target endpoint chord control for a circular residual piece | PolygonalReplacementCircularTargetEndpointChordControlFromHalfspace, PolygonalReplacementCircularTargetRetainedHalfspacePoint |
| PolygonalReplacementCircularTargetEndpointChordControlFromHalfspace | helper | proof | closed | - | Target endpoint chord control from a retained-side halfspace point | PolygonalReplacementCircularEndpointSupportingHalfspace, PolygonalReplacementTargetEndpointControlDiskNeighborhood |
| PolygonalReplacementCircularTargetRetainedHalfspacePoint | helper | proof | closed | - | Target retained halfspace point on a circular residual piece | PolygonalReplacementCircleOutsideNearSupportingCoordinate, PolygonalReplacementCircularTargetEndpointCenterOrder, PolygonalReplacementCircularTargetRetainedPoint |
| PolygonalReplacementCircularTargetRetainedPoint | helper | proof | closed | - | Nearby retained points before a circular target endpoint | PolygonalReplacementCircularResidualPieceCircleData |
| PolygonalReplacementCompactIntervalOpenCoverStrictSample | helper | proof | closed | - | Strict finite sampling of an open cover of a compact interval | Preamble |
| PolygonalReplacementControlCenterDisks | helper | proof | closed | - | Pairwise disjoint disks around control centers | GeometricArcDrawing |
| PolygonalReplacementControlDiskData | definition | definition | closed | - | Control disks for a geometric-arc drawing | GeometricArcDrawing |
| PolygonalReplacementControlDisks | helper | proof | closed | - | Existence of control disks for geometric-arc replacement | CircularArcEndpointSphereBranch, CircularArcInteriorSphereBranch, GeometricArcCarrierCompact, GeometricArcCarrierEndpointOrInterior, PolygonalReplacementControlCenterDisks, PolygonalReplacementControlDiskData, StraightSegmentEndpointSphereBranch, StraightSegmentInteriorSphereBranch |
| PolygonalReplacementCrossingNumberFromLocalSum | lemma | proof | closed | - | Crossing-number bound from the local replacement sum | CrossingNumber, GeometricArcDrawing |
| PolygonalReplacementEdgeAssemblies | helper | proof | closed | - | Ordered edge assemblies | PolygonalArcEndpointGluedSegmentCertificates, PolygonalArcEndpointGluedSegmentOccurrence, PolygonalArcEndpointGluedVertices, PolygonalArcEndpointGluedVerticesBasic, PolygonalArcFromEndpointGluedPieces, PolygonalArcReverse, PolygonalReplacementEdgeAssemblyData, PolygonalReplacementLocalPieceLists |
| PolygonalReplacementEdgeAssemblyData | definition | definition | closed | - | Ordered edge assembly data | PolygonalReplacementLocalDiskFillingData |
| PolygonalReplacementEdgeBoundaryEndpointData | definition | definition | closed | - | - | PolygonalReplacementBoundaryPointData |
| PolygonalReplacementEdgeBoundaryEndpointDataExists | helper | proof | closed | - | Endpoint boundary points for every oriented edge | PolygonalReplacementEdgeBoundaryEndpointData |
| PolygonalReplacementEndpointBoundaryParamOrder | helper | proof | closed | - | Endpoint control-boundary parameters are ordered | PolygonalReplacementEdgeBoundaryEndpointData |
| PolygonalReplacementEndpointDeletedIntervals | helper | proof | closed | - | Endpoint deleted intervals | PolygonalReplacementEndpointBoundaryParamOrder |
| PolygonalReplacementForGeometricArcs | lemma | proof | closed | - | Polygonal replacement for finite geometric-arc drawings | CrossingInjectionIntoBranchPairs, EndpointFixedPolygonalDiskFilling, GeometricArcDrawing, PolygonalReplacementControlDisks, PolygonalReplacementCrossingNumberFromLocalSum, PolygonalReplacementEdgeAssemblies, PolygonalReplacementLocalDiskFillings, PolygonalReplacementOrdinaryDrawingFromAssemblies, PolygonalReplacementTubeChains |
| PolygonalReplacementIntersectionCenterEndpointParamOrder | helper | proof | closed | - | Intersection-center parameters lie between endpoint cuts | PolygonalReplacementEndpointBoundaryParamOrder |
| PolygonalReplacementIntersectionCutOpenBallIff | helper | proof | closed | - | Open intersection-disk parameters are exactly the cut interval | PolygonalReplacementIntersectionDiskCutOrder |
| PolygonalReplacementIntersectionDiskChains | helper | proof | closed | - | Intersection-disk chains for polygonal replacement | EndpointFixedPolygonalDiskFilling, PolygonalReplacementTubeChainData |
| PolygonalReplacementIntersectionDiskCutOrder | helper | proof | closed | - | Ordered intersection-disk cuts on an oriented edge | PolygonalReplacementEdgeBoundaryEndpointData |
| PolygonalReplacementLocalDiskFillingData | definition | definition | closed | - | Local disk filling data for polygonal replacement | PolygonalReplacementTubeChainData |
| PolygonalReplacementLocalDiskFillings | helper | proof | closed | - | Local fillings inside the control disks | EndpointFixedPolygonalDiskFilling, PolygonalReplacementIntersectionDiskChains, PolygonalReplacementLocalDiskFillingData, PolygonalReplacementVertexDiskSpokes |
| PolygonalReplacementLocalPieceLists | helper | proof | closed | - | Finite local replacement piece lists | PolygonalReplacementLocalDiskFillingData |
| PolygonalReplacementOrdinaryDrawingFromAssemblies | helper | proof | closed | - | Ordinary drawing from assembled replacement edges | OrdinaryPolygonalDrawing, PolygonalReplacementEdgeAssemblyData |
| PolygonalReplacementOutsideControlDisksDistinctEdgesDisjoint | helper | proof | closed | - | Distinct edge carriers are disjoint outside the control disks | PolygonalReplacementControlDiskData |
| PolygonalReplacementPerEdgeCutSequence | helper | proof | closed | - | Per-edge ordered intersection cut sequences | PolygonalReplacementIntersectionDiskCutOrder |
| PolygonalReplacementResidualIntervalPieceBasicData | definition | definition | closed | - | Basic residual interval-piece data | PolygonalReplacementEdgeBoundaryEndpointData |
| PolygonalReplacementResidualIntervalPieceBasicDataExists | helper | proof | closed | - | Basic residual pieces from the certified skeleton | PolygonalReplacementResidualIntervalPieceBasicData, PolygonalReplacementResidualPieceSkeletonParameterBounds |
| PolygonalReplacementResidualIntervalPieceBoundaryFields | helper | proof | closed | - | Boundary fields for certified residual interval pieces | PolygonalReplacementResidualIntervalPieceControlComplement |
| PolygonalReplacementResidualIntervalPieceControlComplement | helper | proof | closed | - | Control-complement facts for certified residual interval pieces | PolygonalReplacementResidualIntervalPieceBasicData, PolygonalReplacementResidualPieceSkeletonParameterBounds, PolygonalReplacementRetainedIntervalIntersectionDiskComplement, PolygonalReplacementRetainedIntervalVertexDiskAvoidance |
| PolygonalReplacementResidualIntervalPieceEndpointBoundaryAlternatives | helper | proof | closed | - | Endpoint boundary alternatives for residual interval pieces | PolygonalReplacementResidualIntervalPieceBasicData |
| PolygonalReplacementResidualIntervalPieceExactIntersectionGaps | helper | proof | closed | - | Exact intersection gaps for certified residual interval pieces | PolygonalReplacementResidualIntervalPieceBoundaryFields |
| PolygonalReplacementResidualIntervalPieceIntersectionAttachment | helper | proof | closed | - | Residual pieces attach uniquely to intersection boundary points | PolygonalReplacementResidualIntervalPieceExactIntersectionGaps |
| PolygonalReplacementResidualIntervalPieceVertexAttachment | helper | proof | closed | - | Residual pieces attach uniquely to vertex boundary points | PolygonalReplacementResidualIntervalPieceEndpointBoundaryAlternatives |
| PolygonalReplacementResidualIntervalPiecesPairwiseDisjoint | helper | proof | closed | - | Basic residual interval pieces are pairwise disjoint | PolygonalReplacementOutsideControlDisksDistinctEdgesDisjoint, PolygonalReplacementResidualIntervalPieceBasicData |
| PolygonalReplacementResidualOriginalPieceClosedBallContactOnlyEndpoint | helper | proof | closed | - | Closed control-disk contacts of residual original pieces | PolygonalReplacementResidualPieceData |
| PolygonalReplacementResidualPieceData | definition | definition | closed | - | Residual original pieces outside the control disks | PolygonalReplacementEdgeBoundaryEndpointData |
| PolygonalReplacementResidualPieceDataExists | helper | proof | closed | - | Existence of the full residual-piece datum | PolygonalReplacementResidualIntervalPieceIntersectionAttachment, PolygonalReplacementResidualIntervalPieceVertexAttachment, PolygonalReplacementResidualIntervalPiecesPairwiseDisjoint, PolygonalReplacementResidualPieceData |
| PolygonalReplacementResidualPieceEndpointParameterSeparation | helper | proof | closed | - | Residual endpoint parameter separation | PolygonalReplacementResidualPieceData, PositiveSeparation |
| PolygonalReplacementResidualPieceSkeleton | helper | proof | closed | - | Finite skeleton of retained residual intervals | GeometricArcDrawing, PolygonalReplacementResidualPieceSkeletonData, PolygonalReplacementRetainedParameterIntervals |
| PolygonalReplacementResidualPieceSkeletonData | definition | definition | closed | - | Residual-piece skeleton data | GeometricArcDrawing |
| PolygonalReplacementResidualPieceSkeletonParameterBounds | helper | proof | closed | - | Skeleton intervals lie between endpoint cuts | PolygonalReplacementResidualPieceSkeletonData |
| PolygonalReplacementResidualPieceTubeNeighborhoods | helper | proof | closed | - | Disjoint tube neighborhoods for residual pieces | PolygonalReplacementResidualPieceData, PositiveSeparation |
| PolygonalReplacementRetainedIntervalCutAvoidance | helper | proof | closed | - | Retained intervals avoid deleted cut intervals | Preamble |
| PolygonalReplacementRetainedIntervalCutCoverage | helper | proof | closed | - | Parameters outside deleted cut intervals lie in a retained interval | Preamble |
| PolygonalReplacementRetainedIntervalIntersectionDiskComplement | helper | proof | closed | - | Retained skeleton intervals are the intersection-disk complement | PolygonalReplacementControlDiskData, PolygonalReplacementIntersectionCutOpenBallIff, PolygonalReplacementResidualPieceSkeletonParameterBounds, PolygonalReplacementRetainedIntervalCutAvoidance, PolygonalReplacementRetainedIntervalCutCoverage |
| PolygonalReplacementRetainedIntervalVertexDiskAvoidance | helper | proof | closed | - | Retained skeleton intervals avoid vertex disk interiors | PolygonalReplacementEdgeBoundaryEndpointData, PolygonalReplacementEndpointDeletedIntervals, PolygonalReplacementResidualPieceSkeletonParameterBounds |
| PolygonalReplacementRetainedParameterIntervals | helper | proof | closed | - | Retained intervals from an ordered cut list | Preamble |
| PolygonalReplacementSourceEndpointControlDiskNeighborhood | helper | proof | closed | - | A safe source-endpoint neighborhood for residual pieces | PolygonalReplacementControlDiskData, PolygonalReplacementResidualPieceData |
| PolygonalReplacementStraightResidualPieceChainInTube | helper | proof | closed | - | Straight residual pieces have tube-contained chains | PolygonalReplacementStraightResidualPieceSegment, StraightSegmentPolygonalArc |
| PolygonalReplacementStraightResidualPieceSegment | helper | proof | closed | - | A straight residual piece is its endpoint segment | PolygonalReplacementResidualPieceData |
| PolygonalReplacementStraightSegmentDisjointCutOrder | helper | proof | closed | - | Ordered cuts made by disjoint disks on a straight segment | Preamble |
| PolygonalReplacementTargetEndpointControlDiskNeighborhood | helper | proof | closed | - | A safe target-endpoint neighborhood for residual pieces | PolygonalReplacementControlDiskData, PolygonalReplacementResidualPieceData |
| PolygonalReplacementTubeChainData | definition | definition | closed | - | Tube-chain data outside the control disks | PolygonalArc, PolygonalReplacementControlDiskData |
| PolygonalReplacementTubeChains | helper | proof | closed | - | Polygonal tube chains outside the control disks | CircleLineNoThreePoints, CircularOrderedSamplesBasicChordControls, CircularOrderedSamplesNonadjacentChordInteriors, PolygonalArcFromCircularOrderedSamples, PolygonalReplacementBoundaryPointDataExists, PolygonalReplacementBoundaryPointParametersExist, PolygonalReplacementCircleOutsideNearSupportingCoordinate, PolygonalReplacementCircularEndpointChordPair, PolygonalReplacementCircularEndpointSupportingHalfspace, PolygonalReplacementCircularMiddleSubarcFiniteSafeConvexCover, PolygonalReplacementCircularMiddleSubarcSafeInTube, PolygonalReplacementCircularMiddleSubarcSampledBySafeCover, PolygonalReplacementCircularResidualPieceChainInTube, PolygonalReplacementCircularResidualPieceCircleData, PolygonalReplacementCircularSourceEndpointCenterOrder, PolygonalReplacementCircularSourceEndpointChordControl, PolygonalReplacementCircularSourceEndpointChordControlFromHalfspace, PolygonalReplacementCircularSourceRetainedHalfspacePoint, PolygonalReplacementCircularSourceRetainedPoint, PolygonalReplacementCircularTargetEndpointCenterOrder, PolygonalReplacementCircularTargetEndpointChordControl, PolygonalReplacementCircularTargetEndpointChordControlFromHalfspace, PolygonalReplacementCircularTargetRetainedHalfspacePoint, PolygonalReplacementCircularTargetRetainedPoint, PolygonalReplacementEdgeBoundaryEndpointDataExists, PolygonalReplacementEndpointBoundaryParamOrder, PolygonalReplacementEndpointDeletedIntervals, PolygonalReplacementIntersectionCenterEndpointParamOrder, PolygonalReplacementIntersectionCutOpenBallIff, PolygonalReplacementIntersectionDiskCutOrder, PolygonalReplacementPerEdgeCutSequence, PolygonalReplacementResidualIntervalPieceBasicDataExists, PolygonalReplacementResidualIntervalPieceControlComplement, PolygonalReplacementResidualOriginalPieceClosedBallContactOnlyEndpoint, PolygonalReplacementResidualPieceDataExists, PolygonalReplacementResidualPieceSkeleton, PolygonalReplacementResidualPieceTubeNeighborhoods, PolygonalReplacementRetainedParameterIntervals, PolygonalReplacementSourceEndpointControlDiskNeighborhood, PolygonalReplacementStraightResidualPieceChainInTube, PolygonalReplacementStraightSegmentDisjointCutOrder, PolygonalReplacementTargetEndpointControlDiskNeighborhood, PolygonalReplacementTubeChainData |
| PolygonalReplacementVertexDiskSpokes | helper | proof | closed | - | Vertex-disk spokes for polygonal replacement | PolygonalReplacementTubeChainData, StraightSegmentPolygonalArc |
| PolygonalSideStrips | definition | definition | closed | - | - | PolygonalArc |
| PolygonalSideStripsReverseOfSameCarrier | lemma | proof | closed | - | - | PolygonalArc, PolygonalSideStrips |
| PolygonallyPathConnected | definition | definition | closed | - | - | PolygonalPath |
| PositiveSeparation | lemma | proof | closed | - | - | Preamble |
| Preamble | preamble | preamble | closed | - | - | - |
| RealSegmentChainUnion | helper | proof | closed | - | - | Preamble |
| RichLinesBound | theorem | proof | open | - | - | IsAffineLine, LineIncidences, SzemerediTrotter |
| ScreenedVertexListPolygonalPath | helper | proof | closed | - | Screened vertex-list polygonal path | FinitePolygonalSet, PolygonalPath, PolygonalPathInGeneralPosition |
| SegmentFiniteSetComplementDense | helper | proof | closed | - | - | Preamble |
| SegmentSameRayInitialSubsegment | helper | proof | closed | - | - | Preamble |
| SimpleClosedCurveAsFinitePolygonalSet | lemma | proof | closed | - | - | FinitePolygonalSet, PolygonalArc, PolygonalArcFinitePolygonalSet, SimpleClosedPolygonalCurve |
| SimpleClosedPolygonalCurve | definition | definition | closed | - | - | PolygonalArc |
| SimpleClosedPolygonalCurveComplementOpen | lemma | proof | closed | - | - | FinitePolygonalSet, PolygonalArc, SimpleClosedCurveAsFinitePolygonalSet, SimpleClosedPolygonalCurve |
| SimpleClosedPolygonalCurveEdgeArcTraversalList | helper | proof | closed | - | Cyclic traversal list of the edge arcs | SimpleClosedPolygonalCurve |
| SingleVertexPolygonalScreening | helper | proof | closed | - | Single moving-vertex screening | FinitePointLineAvoidance, FinitePolygonalSet |
| SingletonPathInGeneralPosition | lemma | proof | closed | - | - | FinitePolygonalSet, PolygonalPath, PolygonalPathInGeneralPosition |
| StraightSegmentEndpointSphereBranch | helper | proof | closed | - | Endpoint sphere cut of a straight segment | Preamble |
| StraightSegmentFirstHitPrefix | helper | proof | closed | - | - | Preamble |
| StraightSegmentInteriorSphereBranch | helper | proof | closed | - | Interior sphere cut of a straight segment | Preamble |
| StraightSegmentPolygonalArc | lemma | proof | closed | - | A nondegenerate segment is a polygonal arc | PolygonalArc |
| SumFaceDegrees | lemma | proof | closed | - | - | PlaneFaceData |
| SzemerediTrotter | theorem | proof | open | - | - | CrossingLemma, IsAffineLine, LineIncidences, PolygonalReplacementForGeometricArcs |
| TerminalSectorAccess | definition | definition | closed | - | - | PolygonalArc |
| ThreeCoordinateInsideToOutsideSideCountOdd | helper | proof | closed | - | - | Preamble |
| ThreeCoordinateOutsideToOutsideSideCountEven | helper | proof | closed | - | - | Preamble |
| ThreeCoordinateSideEventNonconstantOfFinite | helper | proof | closed | - | - | Preamble |
| TriangleAffineBasisBarycentricCoordinates | helper | proof | closed | - | - | Preamble |
| TriangleBoundaryCyclicIntersectionMultiplicity | definition | definition | closed | - | - | CyclicCurvePresentation |
| TriangleBoundaryCyclicIntersectionOccurrenceSet | definition | definition | closed | - | - | CyclicCurvePresentation |
| TriangleBoundaryEvenIntersections | lemma | proof | closed | - | - | CyclicCurvePresentation, CyclicPresentationTriangleGeneralPosition, TriangleBoundaryCyclicIntersectionMultiplicity, TriangleBoundaryMultiplicityEqualsOccurrenceNcard, TriangleBoundaryOccurrenceSetEvenByIntervals |
| TriangleBoundaryMultiplicityEqualsOccurrenceNcard | helper | proof | closed | - | - | CyclicPresentationTriangleGeneralPosition, TriangleBoundaryCyclicIntersectionMultiplicity, TriangleBoundaryCyclicIntersectionOccurrenceSet |
| TriangleBoundaryOccurrenceSetEvenByIntervals | helper | proof | closed | - | - | CyclicPresentationTriangleGeneralPosition, CyclicToggleWeightSumEven, TriangleBoundaryCyclicIntersectionOccurrenceSet, TriangleBoundaryMultiplicityEqualsOccurrenceNcard, TriangleSegmentBoundaryParityToggle |
| TriangleNoncollinearAffineBasis | helper | proof | closed | - | - | Preamble |
| TriangleSegmentBarycentricBoundaryExclusions | helper | proof | closed | - | - | TriangleAffineBasisBarycentricCoordinates |
| TriangleSegmentBarycentricEndpointClosedSideExclusions | helper | proof | closed | - | - | Preamble |
| TriangleSegmentBarycentricSideParameterCounts | helper | proof | closed | - | - | TriangleAffineBasisBarycentricCoordinates, TriangleSegmentParametrizationInjective |
| TriangleSegmentBarycentricSideParameterFiniteness | helper | proof | closed | - | - | TriangleAffineBasisBarycentricCoordinates, TriangleSegmentParametrizationInjective |
| TriangleSegmentBoundaryParityToggle | helper | proof | closed | - | - | AffineInterpolationInteriorZeroParity, Preamble, ThreeCoordinateInsideToOutsideSideCountOdd, ThreeCoordinateOutsideToOutsideSideCountEven, ThreeCoordinateSideEventNonconstantOfFinite, TriangleAffineBasisBarycentricCoordinates, TriangleNoncollinearAffineBasis, TriangleSegmentBarycentricBoundaryExclusions, TriangleSegmentBarycentricEndpointClosedSideExclusions, TriangleSegmentBarycentricSideParameterCounts, TriangleSegmentBarycentricSideParameterFiniteness, TriangleSegmentNoOverlapIntersectionSubsingleton, TriangleSegmentParametrizationInjective |
| TriangleSegmentNoOverlapIntersectionSubsingleton | helper | proof | closed | - | - | Preamble |
| TriangleSegmentParametrizationInjective | helper | proof | closed | - | - | Preamble |
| TwoCirclesIntersectionsAtMostTwo | helper | proof | closed | - | Two circles meet in at most two points | Preamble |
| UnitCircle | definition | definition | closed | - | - | Preamble |
| UnitCircleCyclicAngleArcRealization | helper | proof | closed | - | - | UnitCircle, UnitCircleCyclicAngleData |
| UnitCircleCyclicAngleBasicOrder | helper | proof | closed | - | - | UnitCircleCyclicAngleData |
| UnitCircleCyclicAngleData | definition | definition | closed | - | - | UnitCircle |
| UnitCircleCyclicAngleOrder | helper | proof | closed | - | - | UnitCircle, UnitCircleCyclicAngleBasicOrder, UnitCircleCyclicAngleData, UnitCircleFundamentalAngles |
| UnitCircleCyclicSuccessorArcs | helper | proof | closed | - | - | UnitCircle, UnitCircleCyclicAngleArcRealization, UnitCircleCyclicAngleOrder |
| UnitCircleFundamentalAngles | helper | proof | closed | - | - | UnitCircle |
| UnitCircleIncidenceCount | definition | definition | closed | - | - | UnitCircle |
| UnitCircleIncidenceDoubleCount | lemma | proof | closed | - | - | UnitCircle, UnitCircleIncidenceCount, unitDist |
| UnitCircleRetainedArcDrawingAssembly | helper | proof | closed | - | - | GeometricArcDrawing, UnitCircle, UnitCirclesIntersectionsAtMostTwo |
| UnitCircleRetainedArcEndpointQuotient | helper | proof | closed | - | - | UnitCircle, UnitCircleCyclicSuccessorArcs, UnitCirclesIntersectionsAtMostTwo |
| UnitCircleRetainedArcQuotientDrawing | helper | proof | closed | - | - | GeometricArcDrawing, UnitCircle, UnitCircleRetainedArcDrawingAssembly, UnitCircleRetainedArcEndpointQuotient, UnitCirclesIntersectionsAtMostTwo |
| UnitCircleRetainedIncidenceLowerBound | helper | proof | closed | - | - | UnitCircle, UnitCircleIncidenceCount, UnitCircleIncidenceDoubleCount, unitDist |
| UnitCirclesIntersectionsAtMostTwo | lemma | proof | closed | - | - | UnitCircle |
| UnitDistanceArcGraph | lemma | proof | closed | - | - | CrossingNumber, PolygonalReplacementForGeometricArcs, UnitCircle, UnitCircleIncidenceCount, UnitCircleIncidenceDoubleCount, UnitCirclesIntersectionsAtMostTwo, UnitDistanceArcSelectionDrawing, unitDist |
| UnitDistanceArcSelectionDrawing | helper | proof | closed | - | - | EndpointPairMultiplicitySimpleGraph, GeometricArcDrawing, UnitCircle, UnitCircleIncidenceCount, UnitCircleIncidenceDoubleCount, UnitCircleRetainedArcQuotientDrawing, UnitCircleRetainedIncidenceLowerBound, UnitCirclesIntersectionsAtMostTwo, unitDist |
| unitDist | definition | definition | closed | - | - | Preamble |
| unit_distance_upper_bound | theorem | proof | closed | - | - | CrossingLemma, UnitDistanceArcGraph |

**Total:** 466 nodes | **Closed:** 439 | **Open:** 27
