import Tablet.OrdinaryPolygonalDrawing
import Tablet.TwoSegmentPolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: OrdinaryPolygonalDrawingNonempty]
lemma OrdinaryPolygonalDrawingNonempty {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    Nonempty (OrdinaryPolygonalDrawing G) := by
-- BODY
  classical
  -- Paper construction: place the vertices injectively, then draw the edges
  -- one at a time through bend points avoiding a finite forbidden set.
  sorry
