import Tablet.TerminalSectorAccess
import Tablet.TerminalSectorDetour
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: TerminalSectorDetourConstruction]
lemma TerminalSectorDetourConstruction
    (Old Bad DeltaX Qx : Set (EuclideanSpace ℝ (Fin 2)))
    (y : EuclideanSpace ℝ (Fin 2)) :
    Set.Finite Bad →
      Convex ℝ Qx →
        y ∈ Qx →
          TerminalSectorAccess Old DeltaX Qx y →
            Nonempty (TerminalSectorDetour Old Bad DeltaX Qx y) := by
-- BODY
  sorry
