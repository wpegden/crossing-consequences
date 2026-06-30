# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| CrossingLemma | theorem | proof | open | - | - | LinearCrossingInequality, NoAdjacentMinimalDrawing |
| CrossingNumber | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| IsAffineLine | definition | definition | closed | - | - | Preamble |
| LineIncidences | definition | definition | closed | - | - | IsAffineLine |
| LinearCrossingInequality | lemma | proof | open | - | - | CrossingNumber, NoAdjacentMinimalDrawing, PlanarEdgeBound |
| NoAdjacentMinimalDrawing | lemma | proof | open | - | - | CrossingNumber |
| OrdinaryPolygonalDrawing | definition | definition | closed | - | - | PolygonalArc |
| PlanarEdgeBound | lemma | proof | open | - | - | OrdinaryPolygonalDrawing |
| PolygonalArc | definition | definition | closed | - | - | Preamble |
| Preamble | preamble | preamble | closed | - | - | - |
| RichLinesBound | theorem | proof | open | - | - | IsAffineLine, SzemerediTrotter |
| SzemerediTrotter | theorem | proof | open | - | - | CrossingLemma, IsAffineLine, LineIncidences |
| UnitCircle | definition | definition | closed | - | - | Preamble |
| UnitCircleIncidenceCount | definition | definition | closed | - | - | UnitCircle |
| UnitCircleIncidenceDoubleCount | lemma | proof | open | - | - | UnitCircleIncidenceCount, unitDist |
| UnitCirclesIntersectionsAtMostTwo | lemma | proof | open | - | - | UnitCircle |
| UnitDistanceArcGraph | lemma | proof | open | - | - | CrossingNumber, OrdinaryPolygonalDrawing, UnitCircle, UnitCircleIncidenceCount, UnitCircleIncidenceDoubleCount, UnitCirclesIntersectionsAtMostTwo, unitDist |
| unitDist | definition | definition | closed | - | - | Preamble |
| unit_distance_upper_bound | theorem | proof | open | - | - | CrossingLemma, UnitDistanceArcGraph |

**Total:** 18 nodes | **Closed:** 8 | **Open:** 10
