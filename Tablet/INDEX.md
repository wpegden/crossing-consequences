# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| ConnectedEulerFormula | lemma | proof | open | - | - | DeleteNonbridgeMergesFaces, PlaneTreeOneFace |
| ConnectedPlanarEdgeBound | lemma | proof | open | - | - | ConnectedEulerFormula, FaceDegreeLowerBound, PlaneFaceData, SumFaceDegrees |
| CrossingLemma | theorem | proof | open | - | - | LinearCrossingInequality, NoAdjacentMinimalDrawing |
| CrossingNumber | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| DartSuccessorPreservesFace | lemma | proof | open | - | - | PlaneFaceData, PolygonalArcCollar |
| DeleteNonbridgeMergesFaces | lemma | proof | open | - | - | FinitePolygonalPerturbation, PlaneFaceData, PolygonalArcCollar, PolygonalJordanSeparation |
| EndpointFixedPolygonalDiskFilling | lemma | proof | open | - | Endpoint-fixed polygonal filling of a disk | PolygonalArc |
| FaceDegreeLowerBound | lemma | proof | open | - | - | DartSuccessorPreservesFace, PlaneFaceData, PolygonalArcCollar |
| FinitePolygonalPerturbation | lemma | proof | open | - | - | PolygonalArc |
| GeometricArcDrawing | definition | definition | closed | - | - | Preamble |
| IsAffineLine | definition | definition | closed | - | - | Preamble |
| LineIncidences | definition | definition | closed | - | - | IsAffineLine |
| LinearCrossingInequality | lemma | proof | open | - | - | CrossingNumber, NoAdjacentMinimalDrawing, PlanarEdgeBound |
| NoAdjacentMinimalDrawing | lemma | proof | open | - | - | CrossingNumber |
| OrdinaryPolygonalDrawing | definition | definition | closed | - | - | PolygonalArc |
| PendantArcComplementConnected | lemma | proof | open | - | - | PolygonalArc, PolygonalArcCollar |
| PlanarEdgeBound | lemma | proof | open | - | - | ConnectedPlanarEdgeBound, OrdinaryPolygonalDrawing |
| PlaneFaceData | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| PlaneTreeOneFace | lemma | proof | open | - | - | PendantArcComplementConnected, PlaneFaceData |
| PolygonalArc | definition | definition | closed | - | - | Preamble |
| PolygonalArcCollar | lemma | proof | open | - | - | OrdinaryPolygonalDrawing, PolygonalArc |
| PolygonalJordanSeparation | lemma | proof | open | - | - | PolygonalArc |
| PolygonalReplacementForGeometricArcs | lemma | proof | open | - | Polygonal replacement for finite geometric-arc drawings | CrossingNumber, EndpointFixedPolygonalDiskFilling, GeometricArcDrawing |
| Preamble | preamble | preamble | closed | - | - | - |
| RichLinesBound | theorem | proof | open | - | - | IsAffineLine, LineIncidences, SzemerediTrotter |
| SumFaceDegrees | lemma | proof | open | - | - | PlaneFaceData |
| SzemerediTrotter | theorem | proof | open | - | - | CrossingLemma, IsAffineLine, LineIncidences, PolygonalReplacementForGeometricArcs |
| UnitCircle | definition | definition | closed | - | - | Preamble |
| UnitCircleIncidenceCount | definition | definition | closed | - | - | UnitCircle |
| UnitCircleIncidenceDoubleCount | lemma | proof | open | - | - | UnitCircle, UnitCircleIncidenceCount, unitDist |
| UnitCirclesIntersectionsAtMostTwo | lemma | proof | open | - | - | UnitCircle |
| UnitDistanceArcGraph | lemma | proof | open | - | - | CrossingNumber, PolygonalReplacementForGeometricArcs, UnitCircle, UnitCircleIncidenceCount, UnitCircleIncidenceDoubleCount, UnitCirclesIntersectionsAtMostTwo, unitDist |
| unitDist | definition | definition | closed | - | - | Preamble |
| unit_distance_upper_bound | theorem | proof | open | - | - | CrossingLemma, UnitDistanceArcGraph |

**Total:** 33 nodes | **Closed:** 10 | **Open:** 23
