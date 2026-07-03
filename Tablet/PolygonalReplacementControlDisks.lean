import Tablet.PolygonalReplacementControlDiskData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementControlDisks]
lemma PolygonalReplacementControlDisks {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    Nonempty (PolygonalReplacementControlDiskData G D) := by
-- BODY
  sorry
