import Tablet.CrossingNumber
import Tablet.NatSInfRangeAttained
import Tablet.OrdinaryPolygonalDrawing
import Tablet.OrdinaryPolygonalDrawingNonempty

open Classical
noncomputable section

-- [TABLET NODE: CrossingNumberAttained]
lemma CrossingNumberAttained {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∃ D : OrdinaryPolygonalDrawing G,
      D.crossingSet.card = CrossingNumber G ∧
        ∀ D' : OrdinaryPolygonalDrawing G,
          CrossingNumber G ≤ D'.crossingSet.card := by
-- BODY
  classical
  have hnonempty : Nonempty (OrdinaryPolygonalDrawing G) :=
    OrdinaryPolygonalDrawingNonempty G
  simpa [CrossingNumber] using
    (NatSInfRangeAttained
      (α := OrdinaryPolygonalDrawing G)
      (fun D : OrdinaryPolygonalDrawing G => D.crossingSet.card)
      hnonempty)
