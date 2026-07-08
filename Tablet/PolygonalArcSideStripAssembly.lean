import Tablet.PolygonalArcCollarLocalSideData
import Tablet.PolygonalArcMiddleTubeBasicTopology
import Tablet.PolygonalArcMiddleTubeWithoutRelativeInterior
import Tablet.PolygonalArcSideStripRelativeInteriorCoverage
import Tablet.PolygonalArcSideStripSetAlgebra
import Tablet.PolygonalSideStrips

open Classical
noncomputable section

-- [TABLET NODE: PolygonalArcSideStripAssembly]
lemma PolygonalArcSideStripAssembly (γ : PolygonalArc) {η : ℝ}
    (controlRadii : PolygonalArcCollarControlRadii γ η)
    (middleSegments : PolygonalArcCollarMiddleSegmentData γ controlRadii)
    (forbiddenMargins :
      PolygonalArcCollarMiddleForbiddenMargins γ controlRadii middleSegments)
    (orientedTubes :
      PolygonalArcCollarOrientedSeparatedTubeData γ controlRadii middleSegments
        forbiddenMargins)
    (vertexLocalPieces :
      PolygonalArcCollarVertexLocalPieceData γ controlRadii middleSegments
        forbiddenMargins orientedTubes.toPolygonalArcCollarSeparatedTubeData)
    (localSideData :
      PolygonalArcCollarLocalSideData γ controlRadii middleSegments
        forbiddenMargins orientedTubes vertexLocalPieces) :
    ∃ S : PolygonalSideStrips γ,
      S.collar =
          ((⋃ (j : ℕ), ⋃ (hj : j + 1 < γ.vertices.length),
              orientedTubes.toPolygonalArcCollarSeparatedTubeData.tube j hj) ∪
            (⋃ i : Fin γ.vertices.length, localSideData.vertexCollar i)) ∧
        S.leftStrip =
          ((⋃ (j : ℕ), ⋃ (hj : j + 1 < γ.vertices.length),
              orientedTubes.toPolygonalArcCollarSeparatedTubeData.leftHalf j hj) ∪
            (⋃ i : Fin γ.vertices.length, localSideData.leftSidePiece i)) ∧
        S.rightStrip =
          ((⋃ (j : ℕ), ⋃ (hj : j + 1 < γ.vertices.length),
              orientedTubes.toPolygonalArcCollarSeparatedTubeData.rightHalf j hj) ∪
            (⋃ i : Fin γ.vertices.length, localSideData.rightSidePiece i)) ∧
        ∀ z ∈ S.collar, ∃ p ∈ γ.carrier, dist z p < η := by
-- BODY
  let sep := orientedTubes.toPolygonalArcCollarSeparatedTubeData
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((⋃ (j : ℕ), ⋃ (hj : j + 1 < γ.vertices.length), sep.tube j hj) ∪
      (⋃ i : Fin γ.vertices.length, localSideData.vertexCollar i))
  let L : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((⋃ (j : ℕ), ⋃ (hj : j + 1 < γ.vertices.length), sep.leftHalf j hj) ∪
      (⋃ i : Fin γ.vertices.length, localSideData.leftSidePiece i))
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    ((⋃ (j : ℕ), ⋃ (hj : j + 1 < γ.vertices.length), sep.rightHalf j hj) ∪
      (⋃ i : Fin γ.vertices.length, localSideData.rightSidePiece i))
  have htop :=
    PolygonalArcMiddleTubeBasicTopology γ controlRadii middleSegments forbiddenMargins
      orientedTubes
  have hset :=
    PolygonalArcSideStripSetAlgebra γ controlRadii middleSegments forbiddenMargins
      orientedTubes vertexLocalPieces localSideData
  refine ⟨
    { collar := C
      leftStrip := L
      rightStrip := R
      collar_open := ?_
      left_open := ?_
      right_open := ?_
      relativeInterior_subset_collar := ?_
      left_subset_collar := ?_
      right_subset_collar := ?_
      left_connected := by sorry
      right_connected := by sorry
      left_disjoint_arc := by
        exact hset.1
      right_disjoint_arc := by
        exact hset.2.1
      side_strips_disjoint := by
        exact hset.2.2.1
      collar_without_arc := by
        exact hset.2.2.2 },
    ?_, ?_, ?_, ?_⟩
  · dsimp [C]
    exact IsOpen.union
      (isOpen_iUnion fun j => isOpen_iUnion fun hj => htop.1 j hj)
      (isOpen_iUnion fun i => localSideData.vertexCollar_open i)
  · dsimp [L]
    exact IsOpen.union
      (isOpen_iUnion fun j => isOpen_iUnion fun hj => htop.2.1 j hj)
      (isOpen_iUnion fun i => localSideData.leftSidePiece_open i)
  · dsimp [R]
    exact IsOpen.union
      (isOpen_iUnion fun j => isOpen_iUnion fun hj => htop.2.2.1 j hj)
      (isOpen_iUnion fun i => localSideData.rightSidePiece_open i)
  · dsimp [C]
    exact PolygonalArcSideStripRelativeInteriorCoverage γ controlRadii middleSegments
      forbiddenMargins orientedTubes vertexLocalPieces localSideData
  · intro z hz
    dsimp [L, C] at hz ⊢
    rcases hz with hzHalf | hzPiece
    · left
      rcases Set.mem_iUnion.1 hzHalf with ⟨j, hzj⟩
      rcases Set.mem_iUnion.1 hzj with ⟨hj, hzleft⟩
      exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj,
        sep.leftHalf_subset_tube j hj hzleft⟩⟩
    · right
      rcases Set.mem_iUnion.1 hzPiece with ⟨i, hzi⟩
      exact Set.mem_iUnion.2 ⟨i, localSideData.leftSidePiece_subset_vertexCollar i hzi⟩
  · intro z hz
    dsimp [R, C] at hz ⊢
    rcases hz with hzHalf | hzPiece
    · left
      rcases Set.mem_iUnion.1 hzHalf with ⟨j, hzj⟩
      rcases Set.mem_iUnion.1 hzj with ⟨hj, hzright⟩
      exact Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj,
        sep.rightHalf_subset_tube j hj hzright⟩⟩
    · right
      rcases Set.mem_iUnion.1 hzPiece with ⟨i, hzi⟩
      exact Set.mem_iUnion.2 ⟨i, localSideData.rightSidePiece_subset_vertexCollar i hzi⟩
  · rfl
  · rfl
  · rfl
  · intro z hz
    dsimp [C] at hz
    rcases hz with hzTube | hzVertex
    · rcases Set.mem_iUnion.1 hzTube with ⟨j, hzj⟩
      rcases Set.mem_iUnion.1 hzj with ⟨hj, hztube⟩
      exact sep.tube_subset_eta_neighborhood j hj z hztube
    · rcases Set.mem_iUnion.1 hzVertex with ⟨i, hzi⟩
      exact localSideData.vertexCollar_subset_eta_neighborhood i z hzi
