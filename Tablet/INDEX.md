# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| CrossingLemma | theorem | proof | open | - | - | LinearCrossingInequality, NoAdjacentMinimalDrawing |
| CrossingNumber | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| EndpointFixedPolygonalDiskFilling | lemma | proof | open | - | Endpoint-fixed polygonal filling of a disk | PolygonalArc |
| GeometricArcDrawing | definition | definition | closed | - | - | Preamble |
| IsAffineLine | definition | definition | closed | - | - | Preamble |
| LineIncidences | definition | definition | closed | - | - | IsAffineLine |
| LinearCrossingInequality | lemma | proof | open | - | - | CrossingNumber, NoAdjacentMinimalDrawing, PlanarEdgeBound |
| NoAdjacentMinimalDrawing | lemma | proof | open | - | - | CrossingNumber |
| OrdinaryPolygonalDrawing | definition | definition | closed | - | - | PolygonalArc |
| PlanarEdgeBound | lemma | proof | open | - | - | OrdinaryPolygonalDrawing |
| PolygonalArc | definition | definition | closed | - | - | Preamble |
| PolygonalReplacementForGeometricArcs | lemma | proof | open | - | Polygonal replacement for finite geometric-arc drawings | CrossingNumber, EndpointFixedPolygonalDiskFilling, GeometricArcDrawing |
| Preamble | preamble | preamble | closed | - | - | - |
| RichLinesBound | theorem | proof | open | - | - | IsAffineLine, LineIncidences, SzemerediTrotter |
| SzemerediTrotter | theorem | proof | open | - | - | CrossingLemma, IsAffineLine, LineIncidences, PolygonalReplacementForGeometricArcs |
| UnitCircle | definition | definition | closed | - | - | Preamble |
| UnitCircleIncidenceCount | definition | definition | closed | - | - | UnitCircle |
| UnitCircleIncidenceDoubleCount | lemma | proof | open | - | - | UnitCircle, UnitCircleIncidenceCount, unitDist |
| UnitCirclesIntersectionsAtMostTwo | lemma | proof | open | - | - | UnitCircle |
| UnitDistanceArcGraph | lemma | proof | open | - | - | CrossingNumber, PolygonalReplacementForGeometricArcs, UnitCircle, UnitCircleIncidenceCount, UnitCircleIncidenceDoubleCount, UnitCirclesIntersectionsAtMostTwo, unitDist |
| unitDist | definition | definition | closed | - | - | Preamble |
| unit_distance_upper_bound | theorem | proof | open | - | - | CrossingLemma, UnitDistanceArcGraph |

**Total:** 21 nodes | **Closed:** 9 | **Open:** 12
