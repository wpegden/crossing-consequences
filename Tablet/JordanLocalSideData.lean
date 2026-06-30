import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonalSideStrips

open Classical
noncomputable section

-- [TABLET NODE: JordanLocalSideData]
structure JordanLocalSideData (J : SimpleClosedPolygonalCurve) where
-- BODY
  leftRegion : Set (EuclideanSpace ℝ (Fin 2))
  rightRegion : Set (EuclideanSpace ℝ (Fin 2))
  left_nonempty : leftRegion.Nonempty
  right_nonempty : rightRegion.Nonempty
  left_open : IsOpen leftRegion
  right_open : IsOpen rightRegion
  left_connected : IsConnected leftRegion
  right_connected : IsConnected rightRegion
  left_subset_complement : leftRegion ⊆ J.carrierᶜ
  right_subset_complement : rightRegion ⊆ J.carrierᶜ
  carrier_subset_left_closure : J.carrier ⊆ closure leftRegion
  carrier_subset_right_closure : J.carrier ⊆ closure rightRegion
  edge_strips :
    ∀ γ : {γ // γ ∈ J.edgeArcs},
      ∃ S : PolygonalSideStrips γ.1,
        S.leftStrip ⊆ leftRegion ∧ S.rightStrip ⊆ rightRegion
