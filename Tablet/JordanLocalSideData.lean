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
      {S : PolygonalSideStrips γ.1 //
        S.leftStrip ⊆ leftRegion ∧ S.rightStrip ⊆ rightRegion}
  left_vertex_sector :
    ∀ γ : {γ // γ ∈ J.edgeArcs},
      ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
        U.Nonempty ∧ IsOpen U ∧ IsConnected U ∧ U ⊆ J.carrierᶜ ∧
          U ⊆ leftRegion ∧
            (U ∩ (edge_strips γ).1.leftStrip).Nonempty ∧
              (U ∩ (edge_strips (J.successor γ)).1.leftStrip).Nonempty ∧
                γ.1.target ∈ closure U
  right_vertex_sector :
    ∀ γ : {γ // γ ∈ J.edgeArcs},
      ∃ U : Set (EuclideanSpace ℝ (Fin 2)),
        U.Nonempty ∧ IsOpen U ∧ IsConnected U ∧ U ⊆ J.carrierᶜ ∧
          U ⊆ rightRegion ∧
            (U ∩ (edge_strips γ).1.rightStrip).Nonempty ∧
              (U ∩ (edge_strips (J.successor γ)).1.rightStrip).Nonempty ∧
                γ.1.target ∈ closure U
  exterior_ray_access :
    ∃ w u : EuclideanSpace ℝ (Fin 2),
      u ≠ 0 ∧ (w ∈ leftRegion ∨ w ∈ rightRegion) ∧
        ∀ t : ℝ, 0 ≤ t → w + t • u ∈ J.carrierᶜ
