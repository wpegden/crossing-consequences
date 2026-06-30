import Tablet.LinearCrossingInequality
import Tablet.NoAdjacentMinimalDrawing

open Classical
open scoped Real
noncomputable section

-- [TABLET NODE: RandomizedCrossingBound]
lemma RandomizedCrossingBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet]
    (hn : 1 ≤ Fintype.card V)
    (he : 4 * Fintype.card V ≤ G.edgeFinset.card) :
    ((4 * (Fintype.card V : ℝ) / (G.edgeFinset.card : ℝ)) ^ 2 *
          (G.edgeFinset.card : ℝ) -
        3 * (4 * (Fintype.card V : ℝ) / (G.edgeFinset.card : ℝ)) *
          (Fintype.card V : ℝ)) ≤
      (4 * (Fintype.card V : ℝ) / (G.edgeFinset.card : ℝ)) ^ 4 *
        (CrossingNumber G : ℝ) := by
-- BODY
  sorry
