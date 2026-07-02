import Tablet.LinearCrossingInequality
import Tablet.CrossingNumberAttained
import Tablet.InducedSubdrawingBridge
import Tablet.NoAdjacentMinimalDrawing

open Classical
open scoped Real
noncomputable section

-- [TABLET NODE: CrossingLemma]
theorem CrossingLemma {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]
    (hn : 1 ≤ Fintype.card V)
    (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    (G.edgeFinset.card : ℝ) ^ 3 / (100 * (Fintype.card V : ℝ) ^ 2) ≤
      (CrossingNumber G : ℝ) := by
-- BODY
  sorry
