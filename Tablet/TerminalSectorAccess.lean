import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: TerminalSectorAccess]
structure TerminalSectorAccess
    (Old DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 2)) where
-- BODY
  choose_gates :
    ∀ F : Set (EuclideanSpace ℝ (Fin 2)),
      Set.Finite F →
        ∃ z omega : EuclideanSpace ℝ (Fin 2),
          z ∈ DeltaX ∧
            z ∉ Qx ∧
              z ∉ Old ∪ F ∧
                omega ∈ Qx ∧
                  omega ≠ y ∧
                    omega ∉ Old ∪ F ∧
                      segment ℝ z omega ⊆ DeltaX ∧
                        segment ℝ z omega ∩ Qx =
                          ({omega} : Set (EuclideanSpace ℝ (Fin 2))) ∧
                          openSegment ℝ z omega ∩ (Old ∪ F) =
                            (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                            openSegment ℝ omega y ∩ (Old ∪ F) =
                              (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  terminalRegion : Set (EuclideanSpace ℝ (Fin 2))
  terminal_region_open : IsOpen terminalRegion
  terminal_region_subset_delta : terminalRegion ⊆ DeltaX
  terminal_region_disjoint_Q :
    terminalRegion ∩ Qx = (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  choose_terminal_step :
    ∀ (Bad FinalReserved TerminalReserved : Set (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2)),
      Set.Finite Bad →
        IsCompact FinalReserved →
          IsCompact TerminalReserved →
            g ∈ terminalRegion →
              terminalRegion ∩ (Old ∪ Bad ∪ FinalReserved) =
                  (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                terminalRegion ∩ TerminalReserved =
                    ({g} : Set (EuclideanSpace ℝ (Fin 2))) →
                  Qx ∩ TerminalReserved =
                      (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                    ∃ finalPrefix terminalSide terminalConnector : PolygonalArc,
                      ∃ omega : EuclideanSpace ℝ (Fin 2),
                        finalPrefix.source = g ∧
                          finalPrefix.target = terminalSide.source ∧
                            finalPrefix.carrier ⊆ terminalRegion ∧
                              Disjoint finalPrefix.carrier FinalReserved ∧
                                finalPrefix.relativeInterior ∩ (Old ∪ Bad) =
                                  (∅ : Set (EuclideanSpace ℝ (Fin 2))) ∧
                                  finalPrefix.carrier ∩ terminalSide.carrier =
                                    ({terminalSide.source} :
                                      Set (EuclideanSpace ℝ (Fin 2))) ∧
                                    Disjoint TerminalReserved
                                      terminalSide.carrier ∧
                                      Disjoint finalPrefix.carrier
                                        terminalConnector.carrier ∧
                                        Disjoint TerminalReserved
                                          terminalConnector.carrier ∧
                                          terminalSide.source ∈ DeltaX ∧
                                            terminalSide.source ∉ Qx ∧
                                              terminalSide.source ∉ Old ∪ Bad ∧
                                                terminalSide.target = omega ∧
                                                  terminalConnector.source =
                                                    omega ∧
                                                    terminalConnector.target =
                                                      y ∧
                                                      omega ∈ Qx ∧
                                                        omega ≠ y ∧
                                                          omega ∉ Old ∪ Bad ∧
                                                            terminalSide.carrier ⊆
                                                              DeltaX ∧
                                                              terminalSide.carrier ∩
                                                                  Qx =
                                                                ({omega} :
                                                                  Set
                                                                    (EuclideanSpace ℝ
                                                                      (Fin 2))) ∧
                                                                terminalSide.relativeInterior ∩
                                                                    (Old ∪ Bad) =
                                                                  (∅ :
                                                                    Set
                                                                      (EuclideanSpace ℝ
                                                                        (Fin 2))) ∧
                                                                  terminalConnector.carrier ⊆
                                                                    Qx ∧
                                                                    terminalConnector.relativeInterior ∩
                                                                        (Old ∪ Bad) =
                                                                      (∅ :
                                                                        Set
                                                                          (EuclideanSpace ℝ
                                                                            (Fin 2)))
