import Tablet.CrossingNumber
import Tablet.NoAdjacentMinimalDrawing
import Tablet.PlanarEdgeBound

open Classical
noncomputable section

-- [TABLET NODE: LinearCrossingInequality]
lemma LinearCrossingInequality {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    (G.edgeFinset.card : ℤ) - 3 * (Fintype.card V : ℤ) ≤
      (CrossingNumber G : ℤ) := by
-- BODY
  sorry
