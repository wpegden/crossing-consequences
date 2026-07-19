import Tablet.SimpleClosedPolygonalCurve
import Tablet.JordanLocalSideData
import Tablet.PolygonalArc
import Tablet.PolygonalSideStrips
import Tablet.FinitePolygonalSet
import Tablet.PositiveSeparation
import Tablet.JordanCurveSimultaneousCollarDataExists

open Classical
noncomputable section

-- [TABLET NODE: JordanLocalSideConstruction]
lemma JordanLocalSideConstruction (J : SimpleClosedPolygonalCurve) :
    Nonempty (JordanLocalSideData J) := by
-- BODY
  classical
  let Edge := {gamma : PolygonalArc // gamma ∈ J.edgeArcs}
  have edge_nonempty : Nonempty Edge := by
    rcases J.edgeArcs_nonempty with ⟨gamma, hgamma⟩
    exact ⟨⟨gamma, hgamma⟩⟩
  letI : Nonempty Edge := edge_nonempty
  let A : JordanCurveSimultaneousCollarData J :=
    Classical.choice (JordanCurveSimultaneousCollarDataExists J)
  let leftBlock : Edge → Set (EuclideanSpace ℝ (Fin 2)) := fun gamma =>
    (A.sideStrips gamma).leftStrip ∪ A.leftVertexSector gamma
  let rightBlock : Edge → Set (EuclideanSpace ℝ (Fin 2)) := fun gamma =>
    (A.sideStrips gamma).rightStrip ∪ A.rightVertexSector gamma
  let leftRegion : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ gamma, leftBlock gamma
  let rightRegion : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ gamma, rightBlock gamma
  have leftBlock_nonempty (gamma : Edge) : (leftBlock gamma).Nonempty := by
    exact (A.sideStrips gamma).left_connected.nonempty.mono (Set.subset_union_left)
  have rightBlock_nonempty (gamma : Edge) : (rightBlock gamma).Nonempty := by
    exact (A.sideStrips gamma).right_connected.nonempty.mono (Set.subset_union_left)
  have leftBlock_open (gamma : Edge) : IsOpen (leftBlock gamma) := by
    exact (A.sideStrips gamma).left_open.union (A.leftVertexSector_open gamma)
  have rightBlock_open (gamma : Edge) : IsOpen (rightBlock gamma) := by
    exact (A.sideStrips gamma).right_open.union (A.rightVertexSector_open gamma)
  have leftBlock_connected (gamma : Edge) : IsConnected (leftBlock gamma) := by
    apply IsConnected.union
      (s := (A.sideStrips gamma).leftStrip)
      (t := A.leftVertexSector gamma)
    · simpa [Set.inter_comm] using A.leftSector_meets_terminalStrip gamma
    · exact (A.sideStrips gamma).left_connected
    · exact A.leftVertexSector_connected gamma
  have rightBlock_connected (gamma : Edge) : IsConnected (rightBlock gamma) := by
    apply IsConnected.union
      (s := (A.sideStrips gamma).rightStrip)
      (t := A.rightVertexSector gamma)
    · simpa [Set.inter_comm] using A.rightSector_meets_terminalStrip gamma
    · exact (A.sideStrips gamma).right_connected
    · exact A.rightVertexSector_connected gamma
  have leftBlock_subset_complement (gamma : Edge) :
      leftBlock gamma ⊆ J.carrierᶜ := by
    rintro z (hz | hz)
    · exact A.leftStrip_subset_curve_complement gamma hz
    · exact A.leftVertexSector_subset_complement gamma hz
  have rightBlock_subset_complement (gamma : Edge) :
      rightBlock gamma ⊆ J.carrierᶜ := by
    rintro z (hz | hz)
    · exact A.rightStrip_subset_curve_complement gamma hz
    · exact A.rightVertexSector_subset_complement gamma hz
  have leftBlock_successor (gamma : Edge) :
      (leftBlock gamma ∩ leftBlock (J.successor gamma)).Nonempty := by
    rcases A.leftSector_meets_successorInitialStrip gamma with ⟨z, hzSector, hzStrip⟩
    exact ⟨z, Or.inr hzSector, Or.inl hzStrip⟩
  have rightBlock_successor (gamma : Edge) :
      (rightBlock gamma ∩ rightBlock (J.successor gamma)).Nonempty := by
    rcases A.rightSector_meets_successorInitialStrip gamma with ⟨z, hzSector, hzStrip⟩
    exact ⟨z, Or.inr hzSector, Or.inl hzStrip⟩
  have leftBlock_reachable (gamma : Edge) : ∀ n : ℕ,
      Relation.ReflTransGen
        (fun gamma delta : Edge => (leftBlock gamma ∩ leftBlock delta).Nonempty)
        gamma ((J.successor^[n]) gamma) := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact Relation.ReflTransGen.tail ih
          (leftBlock_successor ((J.successor^[n]) gamma))
  have rightBlock_reachable (gamma : Edge) : ∀ n : ℕ,
      Relation.ReflTransGen
        (fun gamma delta : Edge => (rightBlock gamma ∩ rightBlock delta).Nonempty)
        gamma ((J.successor^[n]) gamma) := by
    intro n
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact Relation.ReflTransGen.tail ih
          (rightBlock_successor ((J.successor^[n]) gamma))
  have left_connected : IsConnected leftRegion := by
    apply IsConnected.iUnion_of_reflTransGen leftBlock_connected
    intro gamma delta
    obtain ⟨n, hn⟩ := J.successor_single_cycle gamma delta
    rw [← hn]
    exact leftBlock_reachable gamma n
  have right_connected : IsConnected rightRegion := by
    apply IsConnected.iUnion_of_reflTransGen rightBlock_connected
    intro gamma delta
    obtain ⟨n, hn⟩ := J.successor_single_cycle gamma delta
    rw [← hn]
    exact rightBlock_reachable gamma n
  have leftStrip_subset (gamma : Edge) :
      (A.sideStrips gamma).leftStrip ⊆ leftRegion := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨gamma, Or.inl hz⟩
  have rightStrip_subset (gamma : Edge) :
      (A.sideStrips gamma).rightStrip ⊆ rightRegion := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨gamma, Or.inl hz⟩
  have leftSector_subset (gamma : Edge) :
      A.leftVertexSector gamma ⊆ leftRegion := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨gamma, Or.inr hz⟩
  have rightSector_subset (gamma : Edge) :
      A.rightVertexSector gamma ⊆ rightRegion := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨gamma, Or.inr hz⟩
  have carrier_subset_left_closure : J.carrier ⊆ closure leftRegion := by
    rw [J.carrier_eq]
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨gamma, hzCarrier⟩
    by_cases hzInterior : z ∈ gamma.1.relativeInterior
    · exact closure_mono (leftStrip_subset gamma)
        ((A.sideStrips gamma).relativeInterior_subset_closure_left hzInterior)
    · have hzEnd : z ∈ ({gamma.1.source, gamma.1.target} : Set _) := by
        rw [gamma.1.relativeInterior_eq] at hzInterior
        by_contra hzNotEnd
        exact hzInterior ⟨hzCarrier, hzNotEnd⟩
      rcases hzEnd with hzSource | hzTarget
      · let predecessor : Edge := J.successor.symm gamma
        have predecessor_target : predecessor.1.target = gamma.1.source := by
          dsimp [predecessor]
          simpa using J.adjacent_endpoint (J.successor.symm gamma)
        rw [hzSource, ← predecessor_target]
        exact closure_mono (leftSector_subset predecessor)
          (A.vertex_mem_leftSector_closure predecessor)
      · rw [hzTarget]
        exact closure_mono (leftSector_subset gamma)
          (A.vertex_mem_leftSector_closure gamma)
  have carrier_subset_right_closure : J.carrier ⊆ closure rightRegion := by
    rw [J.carrier_eq]
    intro z hz
    rcases Set.mem_iUnion.mp hz with ⟨gamma, hzCarrier⟩
    by_cases hzInterior : z ∈ gamma.1.relativeInterior
    · exact closure_mono (rightStrip_subset gamma)
        ((A.sideStrips gamma).relativeInterior_subset_closure_right hzInterior)
    · have hzEnd : z ∈ ({gamma.1.source, gamma.1.target} : Set _) := by
        rw [gamma.1.relativeInterior_eq] at hzInterior
        by_contra hzNotEnd
        exact hzInterior ⟨hzCarrier, hzNotEnd⟩
      rcases hzEnd with hzSource | hzTarget
      · let predecessor : Edge := J.successor.symm gamma
        have predecessor_target : predecessor.1.target = gamma.1.source := by
          dsimp [predecessor]
          simpa using J.adjacent_endpoint (J.successor.symm gamma)
        rw [hzSource, ← predecessor_target]
        exact closure_mono (rightSector_subset predecessor)
          (A.vertex_mem_rightSector_closure predecessor)
      · rw [hzTarget]
        exact closure_mono (rightSector_subset gamma)
          (A.vertex_mem_rightSector_closure gamma)
  let edgeStrips :
      ∀ gamma : Edge,
        {S : PolygonalSideStrips gamma.1 //
          S.leftStrip ⊆ leftRegion ∧ S.rightStrip ⊆ rightRegion} := fun gamma =>
    ⟨A.sideStrips gamma, leftStrip_subset gamma, rightStrip_subset gamma⟩
  have exterior_ray_access :
      ∃ w u : EuclideanSpace ℝ (Fin 2),
        u ≠ 0 ∧ (w ∈ leftRegion ∨ w ∈ rightRegion) ∧
          ∀ t : ℝ, 0 ≤ t → w + t • u ∈ J.carrierᶜ := by
    have edgeCarrier_subset (gamma : Edge) : gamma.1.carrier ⊆ J.carrier := by
      rw [J.carrier_eq]
      exact Set.subset_iUnion (fun delta : Edge => delta.1.carrier) gamma
    let VertexIndex := Sigma fun gamma : Edge => Fin gamma.1.vertices.length
    have vertexIndex_nonempty : Nonempty VertexIndex := by
      rcases J.edgeArcs_nonempty with ⟨gamma, hgamma⟩
      have hlength : 0 < gamma.vertices.length := by
        have hlen := gamma.length_ge_two
        omega
      exact ⟨⟨⟨gamma, hgamma⟩, ⟨0, hlength⟩⟩⟩
    have huniv : (Finset.univ : Finset VertexIndex).Nonempty := by
      letI : Nonempty VertexIndex := vertexIndex_nonempty
      exact Finset.univ_nonempty
    obtain ⟨q, -, hqmax⟩ := Finset.exists_max_image
      (Finset.univ : Finset VertexIndex)
      (fun q => q.1.1.vertices[q.2.1] 0) huniv
    let gamma : Edge := q.1
    let i : Fin gamma.1.vertices.length := q.2
    let v : EuclideanSpace ℝ (Fin 2) := gamma.1.vertices[i.1]
    have vertex_coordinate_le (delta : Edge)
        (k : Fin delta.1.vertices.length) :
        delta.1.vertices[k.1] 0 ≤ v 0 := by
      simpa [gamma, i, v] using hqmax ⟨delta, k⟩ (Finset.mem_univ _)
    have curve_coordinate_le (z : EuclideanSpace ℝ (Fin 2))
        (hz : z ∈ J.carrier) : z 0 ≤ v 0 := by
      rw [J.carrier_eq] at hz
      rcases Set.mem_iUnion.mp hz with ⟨delta, hzdelta⟩
      rw [delta.1.carrier_eq] at hzdelta
      rcases hzdelta with ⟨j, hj, hzseg⟩
      have hleft := vertex_coordinate_le delta
        ⟨j, Nat.lt_of_succ_lt hj⟩
      have hright := vertex_coordinate_le delta ⟨j + 1, hj⟩
      rw [segment_eq_image] at hzseg
      rcases hzseg with ⟨p, hp, rfl⟩
      rcases hp with ⟨hp0, hp1⟩
      change 0 ≤ p at hp0
      change p ≤ 1 at hp1
      change (1 - p) * delta.1.vertices[j] 0 +
        p * delta.1.vertices[j + 1] 0 ≤ v 0
      nlinarith
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have u_first : u 0 = 1 := by
      simp [u]
    have u_ne_zero : u ≠ 0 := by
      intro hu
      have hu0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hu
      simp [u] at hu0
    have ray_complement (epsilon : ℝ) (hepsilon : 0 < epsilon) :
        ∀ t : ℝ, 0 ≤ t → v + epsilon • u + t • u ∈ J.carrierᶜ := by
      intro t ht hcarrier
      have hle := curve_coordinate_le _ hcarrier
      have hcoordinate :
          (v + epsilon • u + t • u) 0 = v 0 + epsilon + t := by
        change v 0 + epsilon * u 0 + t * u 0 = v 0 + epsilon + t
        rw [u_first]
        ring
      rw [hcoordinate] at hle
      linarith
    have half_step_mem_ball (center : EuclideanSpace ℝ (Fin 2))
        (r : ℝ) (hr : 0 < r) :
        center + (r / 2) • u ∈ Metric.ball center r := by
      rw [Metric.mem_ball, dist_eq_norm]
      simp [u, norm_smul]
      rw [abs_of_pos hr]
      linarith
    by_cases hiSource : i.1 = 0
    · have hsourceIdx : 0 < gamma.1.vertices.length := by
        have hlen := gamma.1.length_ge_two
        omega
      have hsourceVertex : gamma.1.vertices[0] = gamma.1.source := by
        have hget : gamma.1.vertices[0]? = some gamma.1.vertices[0] :=
          List.getElem?_eq_getElem hsourceIdx
        rw [← List.head?_eq_getElem?, gamma.1.source_eq_head] at hget
        exact Option.some.inj hget.symm
      have hvSource : v = gamma.1.source := by
        simpa [v, hiSource] using hsourceVertex
      let predecessor : Edge := J.successor.symm gamma
      have predecessor_target : predecessor.1.target = gamma.1.source := by
        dsimp [predecessor]
        simpa using J.adjacent_endpoint (J.successor.symm gamma)
      have hvPredecessor : v = predecessor.1.target :=
        hvSource.trans predecessor_target.symm
      let r : ℝ := A.vertexRadius predecessor
      have hr : 0 < r := A.vertexRadius_pos predecessor
      let epsilon : ℝ := r / 2
      let w : EuclideanSpace ℝ (Fin 2) := v + epsilon • u
      have hwball : w ∈ Metric.ball predecessor.1.target r := by
        rw [← hvPredecessor]
        exact half_step_mem_ball v r hr
      have hwoff : w ∉ J.carrier := by
        have hw := ray_complement epsilon (half_pos hr) 0 le_rfl
        simpa [w] using hw
      have hwSector :
          w ∈ A.leftVertexSector predecessor ∪
            A.rightVertexSector predecessor := by
        rw [← A.vertexDisk_complement_partition predecessor]
        exact ⟨hwball, hwoff⟩
      refine ⟨w, u, u_ne_zero, ?_, ?_⟩
      · rcases hwSector with hwLeft | hwRight
        · exact Or.inl (leftSector_subset predecessor hwLeft)
        · exact Or.inr (rightSector_subset predecessor hwRight)
      · intro t ht
        simpa [w] using ray_complement epsilon (half_pos hr) t ht
    · by_cases hiTarget : i.1 + 1 = gamma.1.vertices.length
      · have htargetIdx :
            gamma.1.vertices.length - 1 < gamma.1.vertices.length := by
          have hlen := gamma.1.length_ge_two
          omega
        have hiLast : i.1 = gamma.1.vertices.length - 1 := by omega
        have htargetVertex :
            gamma.1.vertices[gamma.1.vertices.length - 1] =
              gamma.1.target := by
          have hget :
              gamma.1.vertices[gamma.1.vertices.length - 1]? =
                some gamma.1.vertices[gamma.1.vertices.length - 1] :=
            List.getElem?_eq_getElem htargetIdx
          rw [← List.getLast?_eq_getElem?, gamma.1.target_eq_last] at hget
          exact Option.some.inj hget.symm
        have hvTarget : v = gamma.1.target := by
          simpa [v, hiLast] using htargetVertex
        let r : ℝ := A.vertexRadius gamma
        have hr : 0 < r := A.vertexRadius_pos gamma
        let epsilon : ℝ := r / 2
        let w : EuclideanSpace ℝ (Fin 2) := v + epsilon • u
        have hwball : w ∈ Metric.ball gamma.1.target r := by
          rw [← hvTarget]
          exact half_step_mem_ball v r hr
        have hwoff : w ∉ J.carrier := by
          have hw := ray_complement epsilon (half_pos hr) 0 le_rfl
          simpa [w] using hw
        have hwSector :
            w ∈ A.leftVertexSector gamma ∪ A.rightVertexSector gamma := by
          rw [← A.vertexDisk_complement_partition gamma]
          exact ⟨hwball, hwoff⟩
        refine ⟨w, u, u_ne_zero, ?_, ?_⟩
        · rcases hwSector with hwLeft | hwRight
          · exact Or.inl (leftSector_subset gamma hwLeft)
          · exact Or.inr (rightSector_subset gamma hwRight)
        · intro t ht
          simpa [w] using ray_complement epsilon (half_pos hr) t ht
      · have hiPos : 0 < i.1 := Nat.pos_of_ne_zero hiSource
        have hiNext : i.1 + 1 < gamma.1.vertices.length := by
          have hiLt := i.2
          omega
        let r : ℝ := (A.controlRadii gamma).radius i
        have hr : 0 < r := (A.controlRadii gamma).radius_pos i
        let epsilon : ℝ := r / 2
        let w : EuclideanSpace ℝ (Fin 2) := v + epsilon • u
        have hwball : w ∈ Metric.ball gamma.1.vertices[i.1] r := by
          change v + (r / 2) • u ∈ Metric.ball v r
          exact half_step_mem_ball v r hr
        have hwVertexDisk :
            w ∈ (A.vertexLocalPieces gamma).vertexDisk i := by
          rw [(A.vertexLocalPieces gamma).vertexDisk_eq i]
          exact hwball
        have hwVertexCollar :
            w ∈ (A.localSideData gamma).vertexCollar i := by
          rw [(A.localSideData gamma).interior_vertexCollar_eq_vertexDisk i
            hiPos hiNext]
          exact hwVertexDisk
        have hwoff : w ∉ J.carrier := by
          have hw := ray_complement epsilon (half_pos hr) 0 le_rfl
          simpa [w] using hw
        have hwoffRelativeInterior : w ∉ gamma.1.relativeInterior := by
          intro hwInterior
          rw [gamma.1.relativeInterior_eq] at hwInterior
          exact hwoff (edgeCarrier_subset gamma hwInterior.1)
        have hwPieces :
            w ∈ (A.localSideData gamma).leftSidePiece i ∪
              (A.localSideData gamma).rightSidePiece i := by
          rw [← (A.localSideData gamma).vertexCollar_without_arc i]
          exact ⟨hwVertexCollar, hwoffRelativeInterior⟩
        refine ⟨w, u, u_ne_zero, ?_, ?_⟩
        · rcases hwPieces with hwLeft | hwRight
          · exact Or.inl (leftStrip_subset gamma
              (A.localLeftPiece_subset_leftStrip gamma i hwLeft))
          · exact Or.inr (rightStrip_subset gamma
              (A.localRightPiece_subset_rightStrip gamma i hwRight))
        · intro t ht
          simpa [w] using ray_complement epsilon (half_pos hr) t ht
  refine ⟨
    { leftRegion := leftRegion
      rightRegion := rightRegion
      left_nonempty := left_connected.nonempty
      right_nonempty := right_connected.nonempty
      left_open := isOpen_iUnion leftBlock_open
      right_open := isOpen_iUnion rightBlock_open
      left_connected := left_connected
      right_connected := right_connected
      left_subset_complement := Set.iUnion_subset leftBlock_subset_complement
      right_subset_complement := Set.iUnion_subset rightBlock_subset_complement
      carrier_subset_left_closure := carrier_subset_left_closure
      carrier_subset_right_closure := carrier_subset_right_closure
      edge_strips := edgeStrips
      left_vertex_sector := ?_
      right_vertex_sector := ?_
      transverse_segment := by sorry
      exterior_ray_access := exterior_ray_access }⟩
  · intro gamma
    refine ⟨A.leftVertexSector gamma,
      A.leftVertexSector_nonempty gamma,
      A.leftVertexSector_open gamma,
      A.leftVertexSector_connected gamma,
      A.leftVertexSector_subset_complement gamma,
      leftSector_subset gamma, ?_, ?_,
      A.vertex_mem_leftSector_closure gamma⟩
    · simpa [edgeStrips] using A.leftSector_meets_terminalStrip gamma
    · simpa [edgeStrips] using A.leftSector_meets_successorInitialStrip gamma
  · intro gamma
    refine ⟨A.rightVertexSector gamma,
      A.rightVertexSector_nonempty gamma,
      A.rightVertexSector_open gamma,
      A.rightVertexSector_connected gamma,
      A.rightVertexSector_subset_complement gamma,
      rightSector_subset gamma, ?_, ?_,
      A.vertex_mem_rightSector_closure gamma⟩
    · simpa [edgeStrips] using A.rightSector_meets_terminalStrip gamma
    · simpa [edgeStrips] using A.rightSector_meets_successorInitialStrip gamma
