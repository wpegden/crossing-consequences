import Tablet.ComplementComponent
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixSameBetaBlockData]
structure EndpointSidePrefixSameBetaBlockData
    (Aarc Barc BplusArc : PolygonalArc)
    (Rbeta H Bad : Set (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2))
    (Lminus Input Gamma Output Lplus : PolygonalArc) where
-- BODY
  p_mem_Rbeta : p ∈ Rbeta
  inputPort : EuclideanSpace ℝ (Fin 2)
  outputPort : EuclideanSpace ℝ (Fin 2)
  bypassOpen : Set (EuclideanSpace ℝ (Fin 2))
  bypassComponent : Set (EuclideanSpace ℝ (Fin 2))
  input_target : Input.target = inputPort
  gamma_source : Gamma.source = inputPort
  gamma_target : Gamma.target = outputPort
  output_source : Output.source = outputPort
  gamma_carrier_subset : Gamma.carrier ⊆ bypassOpen
  bypass_open : IsOpen bypassOpen
  bypass_component :
    ComplementComponent bypassOpenᶜ bypassComponent
  input_port_mem_component : inputPort ∈ bypassComponent
  output_port_mem_component : outputPort ∈ bypassComponent
  bypass_open_avoids_old :
    bypassOpen ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  left_input_join : Lminus.target = Input.source
  input_gamma_join : Input.target = Gamma.source
  gamma_output_join : Gamma.target = Output.source
  output_right_join : Output.target = Lplus.source
  left_input_meet :
    Lminus.carrier ∩ Input.carrier =
      ({Lminus.target} : Set (EuclideanSpace ℝ (Fin 2)))
  input_gamma_meet :
    Input.carrier ∩ Gamma.carrier =
      ({inputPort} : Set (EuclideanSpace ℝ (Fin 2)))
  gamma_output_meet :
    Gamma.carrier ∩ Output.carrier =
      ({outputPort} : Set (EuclideanSpace ℝ (Fin 2)))
  output_right_meet :
    Output.carrier ∩ Lplus.carrier =
      ({Output.target} : Set (EuclideanSpace ℝ (Fin 2)))
  left_gamma_disjoint : Disjoint Lminus.carrier Gamma.carrier
  left_output_disjoint : Disjoint Lminus.carrier Output.carrier
  left_right_disjoint : Disjoint Lminus.carrier Lplus.carrier
  input_output_disjoint : Disjoint Input.carrier Output.carrier
  input_right_disjoint : Disjoint Input.carrier Lplus.carrier
  gamma_right_disjoint : Disjoint Gamma.carrier Lplus.carrier
  left_target_avoid :
    Lminus.target ∉
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
        Rbeta ∪ H ∪ Bad)
  output_target_avoid :
    Output.target ∉
      (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
        Rbeta ∪ H ∪ Bad)
  left_relativeInterior_avoid :
    Lminus.relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  input_relativeInterior_avoid :
    Input.relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  gamma_relativeInterior_avoid :
    Gamma.relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  output_relativeInterior_avoid :
    Output.relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
  right_relativeInterior_avoid :
    Lplus.relativeInterior ∩
        (Aarc.carrier ∪ Barc.carrier ∪ BplusArc.carrier ∪
          Rbeta ∪ H ∪ Bad) =
      (∅ : Set (EuclideanSpace ℝ (Fin 2)))
