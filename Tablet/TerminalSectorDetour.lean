import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: TerminalSectorDetour]
structure TerminalSectorDetour
    (Old Bad DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 2)) where
-- BODY
  omega : EuclideanSpace ℝ (Fin 2)
  terminalSide : PolygonalArc
  terminalConnector : PolygonalArc
  terminal_source_mem_delta : terminalSide.source ∈ DeltaX
  terminal_source_not_mem_Q : terminalSide.source ∉ Qx
  terminal_source_avoid : terminalSide.source ∉ Old ∪ Bad
  terminal_side_target : terminalSide.target = omega
  terminal_connector_source : terminalConnector.source = omega
  terminal_connector_target : terminalConnector.target = y
  omega_mem_Q : omega ∈ Qx
  omega_ne_target : omega ≠ y
  omega_avoid : omega ∉ Old ∪ Bad
  terminal_side_subset_delta : terminalSide.carrier ⊆ DeltaX
  terminal_side_meets_Q :
    terminalSide.carrier ∩ Qx =
      ({omega} : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_side_relativeInterior_avoid :
    terminalSide.relativeInterior ∩ (Old ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminal_connector_subset_Q : terminalConnector.carrier ⊆ Qx
  terminal_connector_relativeInterior_avoid :
    terminalConnector.relativeInterior ∩ (Old ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
