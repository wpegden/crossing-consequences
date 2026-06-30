import Tablet.FinitePolygonalSet
import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: OrdinaryDrawingImageFinitePolygonalSet]
lemma OrdinaryDrawingImageFinitePolygonalSet {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G) :
    ∃ K : FinitePolygonalSet, K.carrier = OrdinaryDrawingImage G D := by
-- BODY
  sorry
