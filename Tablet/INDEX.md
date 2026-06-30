# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| CrossingLemma | theorem | proof | open | - | - | RandomizedCrossingBound |
| CrossingNumber | definition | definition | closed | - | - | OrdinaryPolygonalDrawing |
| IsAffineLine | definition | definition | closed | - | - | Preamble |
| LineIncidences | definition | definition | closed | - | - | Preamble |
| LinearCrossingInequality | lemma | proof | open | - | - | CrossingNumber, NoAdjacentMinimalDrawing, PlanarEdgeBound |
| NoAdjacentMinimalDrawing | lemma | proof | open | - | - | CrossingNumber |
| OrdinaryPolygonalDrawing | definition | definition | closed | - | - | PolygonalArc |
| PlanarEdgeBound | lemma | proof | open | - | - | OrdinaryPolygonalDrawing |
| PolygonalArc | definition | definition | closed | - | - | Preamble |
| Preamble | preamble | preamble | closed | - | - | - |
| RandomizedCrossingBound | lemma | proof | open | - | - | LinearCrossingInequality, NoAdjacentMinimalDrawing |
| RichLinesBound | theorem | proof | open | - | - | IsAffineLine, SzemerediTrotter |
| SzemerediTrotter | theorem | proof | open | - | - | CrossingLemma, IsAffineLine, LineIncidences |
| UnitCircle | definition | definition | closed | - | - | Preamble |
| UnitCircleIncidenceCount | definition | definition | closed | - | - | UnitCircle |
| UnitCircleIncidenceDoubleCount | lemma | proof | open | - | - | UnitCircleIncidenceCount, unitDist |
| UnitCirclesIntersectionsAtMostTwo | lemma | proof | open | - | - | UnitCircle |
| UnitDistanceGraph | definition | definition | closed | - | - | Preamble |
| UnitDistanceGraphEdgesCount | lemma | proof | open | - | - | UnitDistanceGraph, unitDist |
| unitDist | definition | definition | closed | - | - | Preamble |
| unit_distance_upper_bound | theorem | proof | open | - | - | UnitCircleIncidenceDoubleCount, UnitCirclesIntersectionsAtMostTwo, UnitDistanceGraphEdgesCount |

**Total:** 20 nodes | **Closed:** 9 | **Open:** 11
