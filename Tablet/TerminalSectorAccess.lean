import Tablet.Preamble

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
