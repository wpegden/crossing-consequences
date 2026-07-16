import Tablet.OrdinaryLabeledCrossingDiskFamily

open Classical
noncomputable section

-- [TABLET NODE: OrdinaryLabeledCrossingDiskFamilyExists]
lemma OrdinaryLabeledCrossingDiskFamilyExists {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (D : OrdinaryPolygonalDrawing G) :
    Nonempty (OrdinaryLabeledCrossingDiskFamily G D) := by
-- BODY
  sorry
