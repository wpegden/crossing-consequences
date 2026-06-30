import Tablet.ComplementComponent
import Tablet.PolygonalPath
import Tablet.PolygonallyPathConnected

-- [TABLET NODE: OpenConnectedComponentPolygonallyConnected]
lemma OpenConnectedComponentPolygonallyConnected
    (U C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsOpen U → ComplementComponent Uᶜ C → PolygonallyPathConnected C := by
-- BODY
  sorry
