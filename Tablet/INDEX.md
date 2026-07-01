# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| ArcCrossingEliminationInCollar | lemma | proof | open | - | Collar elimination of finitely many pendant-arc crossings | FinitePolygonalSet, OpenConnectedComponentPolygonallyConnected, PolygonalArcCollar, PolygonalPathInGeneralPosition, PositiveSeparation |
| BigonCorridorSideCopy | lemma | proof | open | - | Finite-corridor side copy for a bigon | FinitePolygonalSet, PolygonalArc |
| BigonReroute | lemma | proof | open | - | Rerouting one side of a polygonal bigon | BigonCorridorSideCopy, EndpointSectorSideCorridor, FinitePolygonalSet, OrdinaryPolygonalDrawing |
| ChargedCrossingDiskConnector | lemma | proof | open | - | Charged crossing-disk connector | FinitePolygonalSet, PolygonalArc |
| ClosedPolygonalPathEvenIntersections | lemma | proof | open | - | - | CyclicCurvePresentation, CyclicCurvePresentationIntersectionMultiplicity, CyclicPresentationTriangleGeneralPosition, FinitePolygonalSet, FinitePolygonalSetCyclicCurvePresentation, PolygonalPathInGeneralPosition, PolygonalPathIntersectionMultiplicity, PolygonalPathMultiplicityCyclicPresentation, SimpleClosedPolygonalCurve, TriangleBoundaryCyclicIntersectionMultiplicity, TriangleBoundaryEvenIntersections |
| ComplementComponent | definition | definition | closed | - | - | Preamble |
| ConnectedEulerFormula | lemma | proof | open | - | - | DeleteNonbridgeMergesFaces, PlaneFaceData, PlaneTreeOneFace |
| ConnectedPlanarEdgeBound | lemma | proof | open | - | - | ConnectedEulerFormula, FaceDegreeLowerBound, PlaneFaceData, PlaneFaceDataExists, SumFaceDegrees |
| CrossingLemma | theorem | proof | open | - | - | LinearCrossingInequality, NoAdjacentMinimalDrawing |
| CrossingNumber | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| CrossingNumberAttained | lemma | proof | open | - | Attainment of the ordinary crossing number | CrossingNumber, OrdinaryPolygonalDrawing |
| CurveLocalSideSeparation | definition | definition | closed | - | - | PolygonalSideStrips, SimpleClosedPolygonalCurve |
| CyclicCurvePresentation | definition | definition | closed | - | - | FinitePolygonalSet, SimpleClosedPolygonalCurve |
| CyclicCurvePresentationIntersectionMultiplicity | definition | definition | closed | - | - | CyclicCurvePresentation, PolygonalPath |
| CyclicPresentationTriangleGeneralPosition | definition | definition | closed | - | - | CyclicCurvePresentation |
| DartSuccessorPreservesFace | lemma | proof | open | - | - | PlaneFaceData |
| DeleteEdgeInheritedFaceData | lemma | proof | open | - | - | ComplementComponent, DeletedEdgeComplementComponents, DrawingFaceComponent, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImage, OrdinaryDrawingImageComplementOpen, PlaneFaceData, PolygonalArc, PolygonalArcCollar, PolygonalSideStrips |
| DeleteEdgeOldFaceMap | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, PlaneFaceData |
| DeleteNonbridgeMergesFaces | lemma | proof | open | - | - | DeleteEdgeInheritedFaceData, DeleteEdgeOldFaceMap, DrawingFaceComponent, FinitePolygonalPerturbation, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImageComplementOpen, PlaneFaceData, PolygonalArcCollar, PolygonalJordanSeparation |
| DeletedEdgeComplementComponents | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, FinitePolygonalPerturbation, OpenConnectedComponentPolygonallyConnected, OrdinaryDrawingImage, OrdinaryDrawingImageComplementOpen, OrdinaryPolygonalDrawing, PlaneFaceData, PolygonalArc, PolygonalArcCollar, PolygonalSideStrips |
| DrawingFaceComponent | definition | definition | closed | - | - | ComplementComponent, OrdinaryDrawingImage |
| EndpointCrossingDiskConnector | lemma | proof | open | - | Endpoint crossing-disk connector | PolygonalArc |
| EndpointFixedPolygonalDiskFilling | lemma | proof | open | - | Endpoint-fixed polygonal filling of a disk | PolygonalArc |
| EndpointSectorSideCorridor | lemma | proof | open | - | Endpoint-sector side corridor | EndpointFixedPolygonalDiskFilling, FinitePolygonalPerturbation, FinitePolygonalSet, PolygonalArc, PolygonalArcCollar, PositiveSeparation |
| EveryFaceIncidentDart | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryDrawingImageCompact, OrdinaryPolygonalDrawing, PlaneFaceData, PolygonalArc, PolygonalSideStrips |
| FaceDegreeLowerBound | lemma | proof | open | - | - | DartSuccessorPreservesFace, EveryFaceIncidentDart, PlaneFaceData |
| FiniteControlDiskFamily | definition | definition | closed | - | - | FinitePolygonalSet, PolygonalArc |
| FiniteControlDiskRetainedSubarcs | lemma | proof | open | - | Retained subarcs outside finite control disks | FiniteControlDiskFamily, OrderedRetainedSubarcFamily, PolygonalArc |
| FinitePolygonalPerturbation | lemma | proof | open | - | - | FinitePolygonalSet, PolygonalPath, PolygonalPathInGeneralPosition |
| FinitePolygonalSet | definition | definition | closed | - | - | Preamble |
| FinitePolygonalSetComplementComponents | lemma | proof | open | - | - | ComplementComponent, FinitePolygonalSet, OpenConnectedComponentPolygonallyConnected, PositiveSeparation |
| FinitePolygonalSetCyclicCurvePresentation | lemma | proof | open | - | - | CyclicCurvePresentation, FinitePolygonalSet, PolygonalArc, SimpleClosedPolygonalCurve |
| GeometricArcDrawing | definition | definition | closed | - | - | Preamble |
| InnermostLensReroute | lemma | proof | open | - | Rerouting an innermost adjacent-edge lens | FinitePolygonalSet, InnermostLensSideCorridor, OrdinaryPolygonalDrawing, PolygonalArc |
| InnermostLensSideCorridor | lemma | proof | open | - | Lens-side corridor with charged crossings | ChargedCrossingDiskConnector, EndpointCrossingDiskConnector, FiniteControlDiskFamily, FiniteControlDiskRetainedSubarcs, FinitePolygonalSet, OrderedRetainedSubarcFamily, OrdinaryPolygonalDrawing, PolygonalArc, PositiveSeparation, PuncturedSideStripCorridor, RetainedSubarcSideOffset, StraightSegmentDiskOffsetGate |
| IsAffineLine | definition | definition | closed | - | - | Preamble |
| JordanComponentFrontiers | lemma | proof | open | - | - | ComplementComponent, JordanLocalSideData, SimpleClosedPolygonalCurveComplementOpen |
| JordanExteriorLocalSideUnbounded | lemma | proof | open | - | - | JordanLocalSideData |
| JordanGenericRayReachesLocalSide | lemma | proof | open | - | - | FinitePolygonalSet, JordanExteriorLocalSideUnbounded, JordanLocalSideData, PolygonalArc, PolygonalSideStrips, SimpleClosedCurveAsFinitePolygonalSet, SimpleClosedPolygonalCurve |
| JordanLocalSideConstruction | lemma | proof | open | - | - | JordanLocalSideData, PolygonalArc, PolygonalSideStrips, PositiveSeparation, SimpleClosedPolygonalCurve |
| JordanLocalSideData | definition | definition | closed | - | - | PolygonalSideStrips, SimpleClosedPolygonalCurve |
| JordanLocalSideDistinctComponents | lemma | proof | open | - | - | ClosedPolygonalPathEvenIntersections, ComplementComponent, FinitePolygonalPerturbation, FinitePolygonalSet, JordanLocalSideData, OpenConnectedComponentPolygonallyConnected, PolygonalArc, PolygonalPath, PolygonalPathInGeneralPosition, PolygonalPathIntersectionMultiplicity, PolygonalSideStrips, PolygonallyPathConnected, SimpleClosedCurveAsFinitePolygonalSet, SimpleClosedPolygonalCurve, SimpleClosedPolygonalCurveComplementOpen |
| JordanRayComponentClassification | lemma | proof | open | - | - | ComplementComponent, JordanExteriorLocalSideUnbounded, JordanGenericRayReachesLocalSide, JordanLocalSideData, JordanLocalSideDistinctComponents, JordanUnboundedComplementComponentUnique |
| JordanUnboundedComplementComponentUnique | lemma | proof | open | - | - | ComplementComponent, FinitePolygonalSet, SimpleClosedCurveAsFinitePolygonalSet |
| LineIncidences | definition | definition | closed | - | - | IsAffineLine |
| LinearCrossingInequality | lemma | proof | open | - | - | CrossingNumber, NoAdjacentMinimalDrawing, PlanarEdgeBound |
| NoAdjacentMinimalDrawing | lemma | proof | open | - | - | BigonReroute, CrossingNumber, CrossingNumberAttained, InnermostLensReroute, OrdinaryPolygonalDrawing |
| OpenConnectedComponentPolygonallyConnected | lemma | proof | open | - | - | ComplementComponent, PolygonalPath, PolygonallyPathConnected |
| OrderedRetainedSubarcFamily | definition | definition | closed | - | - | FiniteControlDiskFamily |
| OrdinaryDrawingImage | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| OrdinaryDrawingImageCompact | lemma | proof | closed | - | - | OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalArc |
| OrdinaryDrawingImageComplementOpen | lemma | proof | open | - | - | OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalArc |
| OrdinaryDrawingImageFinitePolygonalSet | lemma | proof | open | - | - | FinitePolygonalSet, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalArc |
| OrdinaryPolygonalDrawing | definition | definition | closed | - | - | PolygonalArc |
| PendantArcComplementConnected | lemma | proof | open | - | - | ArcCrossingEliminationInCollar, FinitePolygonalPerturbation, FinitePolygonalSet, PolygonalArc, PolygonallyPathConnected |
| PlanarEdgeBound | lemma | proof | open | - | - | ConnectedPlanarEdgeBound, OrdinaryPolygonalDrawing |
| PlaneDrawingDartSectorCompatibility | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PlaneDrawingDartSectorData, PolygonalArc, PolygonalSideStrips, PositiveSeparation |
| PlaneDrawingDartSectorData | definition | definition | closed | - | - | DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalSideStrips |
| PlaneFaceData | definition | definition | closed | - | - | DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalSideStrips |
| PlaneFaceDataExists | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, FinitePolygonalSetComplementComponents, OrdinaryDrawingImage, OrdinaryDrawingImageFinitePolygonalSet, OrdinaryPolygonalDrawing, PlaneDrawingDartSectorCompatibility, PlaneDrawingDartSectorData, PlaneFaceData |
| PlaneTreeOneFace | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryDrawingImageCompact, OrdinaryPolygonalDrawing, PendantArcComplementConnected, PlaneFaceData, PolygonalArc, PolygonallyPathConnected |
| PolygonalArc | definition | definition | closed | - | - | Preamble |
| PolygonalArcCollar | lemma | proof | open | - | - | ComplementComponent, DrawingFaceComponent, OrdinaryDrawingImage, OrdinaryPolygonalDrawing, PolygonalArc, PolygonalSideStrips, PositiveSeparation |
| PolygonalJordanSeparation | lemma | proof | open | - | - | ComplementComponent, CurveLocalSideSeparation, JordanComponentFrontiers, JordanLocalSideConstruction, JordanLocalSideData, JordanRayComponentClassification, OpenConnectedComponentPolygonallyConnected, PolygonallyPathConnected, SimpleClosedPolygonalCurve, SimpleClosedPolygonalCurveComplementOpen |
| PolygonalPath | definition | definition | closed | - | - | Preamble |
| PolygonalPathInGeneralPosition | definition | definition | closed | - | - | FinitePolygonalSet, PolygonalPath |
| PolygonalPathIntersectionMultiplicity | definition | definition | closed | - | - | FinitePolygonalSet, PolygonalPath |
| PolygonalPathMultiplicityCyclicPresentation | lemma | proof | open | - | - | CyclicCurvePresentation, CyclicCurvePresentationIntersectionMultiplicity, FinitePolygonalSet, PolygonalPath, PolygonalPathInGeneralPosition, PolygonalPathIntersectionMultiplicity |
| PolygonalReplacementForGeometricArcs | lemma | proof | open | - | Polygonal replacement for finite geometric-arc drawings | CrossingNumber, EndpointFixedPolygonalDiskFilling, GeometricArcDrawing |
| PolygonalSideStrips | definition | definition | closed | - | - | PolygonalArc |
| PolygonallyPathConnected | definition | definition | closed | - | - | PolygonalPath |
| PositiveSeparation | lemma | proof | open | - | - | Preamble |
| Preamble | preamble | preamble | closed | - | - | - |
| PuncturedSideStripCorridor | lemma | proof | open | - | Punctured polygonal corridor | FiniteControlDiskFamily, FiniteControlDiskRetainedSubarcs, OrderedRetainedSubarcFamily, RetainedSubarcSideOffset |
| RetainedSubarcOffsetBoundaryTrim | lemma | proof | open | - | Side-centerline trims at control-disk boundaries | FiniteControlDiskFamily, OrderedRetainedSubarcFamily, PolygonalArc, PolygonalSideStrips, PositiveSeparation, StraightSegmentDiskOffsetGate |
| RetainedSubarcSideOffset | lemma | proof | open | - | Offset pieces over an ordered retained-subarc family | FiniteControlDiskFamily, FinitePolygonalSet, OrderedRetainedSubarcFamily, PolygonalArc, PolygonalSideStrips, PositiveSeparation, RetainedSubarcOffsetBoundaryTrim |
| RichLinesBound | theorem | proof | open | - | - | IsAffineLine, LineIncidences, SzemerediTrotter |
| SimpleClosedCurveAsFinitePolygonalSet | lemma | proof | open | - | - | FinitePolygonalSet, PolygonalArc, SimpleClosedPolygonalCurve |
| SimpleClosedPolygonalCurve | definition | definition | closed | - | - | PolygonalArc |
| SimpleClosedPolygonalCurveComplementOpen | lemma | proof | open | - | - | FinitePolygonalSet, PolygonalArc, SimpleClosedCurveAsFinitePolygonalSet, SimpleClosedPolygonalCurve |
| StraightSegmentDiskOffsetGate | lemma | proof | open | - | Offset segment gate at a disk boundary | Preamble |
| SumFaceDegrees | lemma | proof | open | - | - | PlaneFaceData |
| SzemerediTrotter | theorem | proof | open | - | - | CrossingLemma, IsAffineLine, LineIncidences, PolygonalReplacementForGeometricArcs |
| TriangleBoundaryCyclicIntersectionMultiplicity | definition | definition | closed | - | - | CyclicCurvePresentation |
| TriangleBoundaryEvenIntersections | lemma | proof | open | - | - | CyclicCurvePresentation, CyclicPresentationTriangleGeneralPosition, TriangleBoundaryCyclicIntersectionMultiplicity |
| UnitCircle | definition | definition | closed | - | - | Preamble |
| UnitCircleIncidenceCount | definition | definition | closed | - | - | UnitCircle |
| UnitCircleIncidenceDoubleCount | lemma | proof | open | - | - | UnitCircle, UnitCircleIncidenceCount, unitDist |
| UnitCirclesIntersectionsAtMostTwo | lemma | proof | open | - | - | UnitCircle |
| UnitDistanceArcGraph | lemma | proof | open | - | - | CrossingNumber, PolygonalReplacementForGeometricArcs, UnitCircle, UnitCircleIncidenceCount, UnitCircleIncidenceDoubleCount, UnitCirclesIntersectionsAtMostTwo, unitDist |
| unitDist | definition | definition | closed | - | - | Preamble |
| unit_distance_upper_bound | theorem | proof | open | - | - | CrossingLemma, UnitDistanceArcGraph |

**Total:** 91 nodes | **Closed:** 30 | **Open:** 61
