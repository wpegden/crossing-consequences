# Tablet Index

| Name | Env | Kind | Status | Labels | Title | Imports |
|------|-----|------|--------|--------|-------|---------|
| IsAffineLine | definition | definition | closed | - | - | Preamble |
| LineIncidences | definition | definition | closed | - | - | Preamble |
| Preamble | preamble | preamble | closed | - | - | - |
| RichLinesBound | theorem | proof | open | - | - | IsAffineLine, SzemerediTrotter |
| SzemerediTrotter | theorem | proof | open | - | - | IsAffineLine, LineIncidences |
| UnitCircle | definition | definition | closed | - | - | Preamble |
| UnitCircleIncidenceCount | definition | definition | closed | - | - | UnitCircle |
| UnitCircleIncidenceDoubleCount | lemma | proof | open | - | - | UnitCircleIncidenceCount, unitDist |
| UnitCirclesIntersectionsAtMostTwo | lemma | proof | open | - | - | UnitCircle |
| UnitDistanceGraph | definition | definition | closed | - | - | Preamble |
| UnitDistanceGraphEdgesCount | lemma | proof | open | - | - | UnitDistanceGraph, unitDist |
| unitDist | definition | definition | closed | - | - | Preamble |
| unit_distance_upper_bound | theorem | proof | open | - | - | UnitCircleIncidenceDoubleCount, UnitCirclesIntersectionsAtMostTwo, UnitDistanceGraphEdgesCount |

**Total:** 12 nodes | **Closed:** 6 | **Open:** 6
