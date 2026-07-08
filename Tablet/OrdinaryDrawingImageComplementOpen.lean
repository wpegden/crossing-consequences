import Tablet.OrdinaryDrawingImage
import Tablet.OrdinaryDrawingImageCompact
import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: OrdinaryDrawingImageComplementOpen]
lemma OrdinaryDrawingImageComplementOpen {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : OrdinaryPolygonalDrawing G) :
    IsOpen (OrdinaryDrawingImage G D)ᶜ := by
-- BODY
  exact (OrdinaryDrawingImageCompact G D).isClosed.isOpen_compl
