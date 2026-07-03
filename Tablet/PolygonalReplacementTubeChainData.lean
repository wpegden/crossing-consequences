import Tablet.PolygonalReplacementControlDiskData
import Tablet.PolygonalArc

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementTubeChainData]
structure PolygonalReplacementTubeChainData {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D) where
-- BODY
  pieceIndex : Type
  pieceIndex_fintype : Fintype pieceIndex
  owner : pieceIndex → G.edgeFinset
  originalPiece : pieceIndex → Set (EuclideanSpace ℝ (Fin 2))
  source : pieceIndex → EuclideanSpace ℝ (Fin 2)
  target : pieceIndex → EuclideanSpace ℝ (Fin 2)
  tube : pieceIndex → Set (EuclideanSpace ℝ (Fin 2))
  chain : pieceIndex → PolygonalArc
  originalPiece_compact : ∀ i, IsCompact (originalPiece i)
  originalPiece_subset_owner : ∀ i, originalPiece i ⊆ D.edgeCarrier (owner i)
  source_mem_originalPiece : ∀ i, source i ∈ originalPiece i
  target_mem_originalPiece : ∀ i, target i ∈ originalPiece i
  source_ne_target : ∀ i, source i ≠ target i
  source_on_control_boundary :
    ∀ i,
      (∃ v : V,
        v ∈ (owner i).1 ∧
          source i ∈
            Metric.sphere (D.vertexPlacement v) (controlDisks.vertexRadius v) ∧
            source i ∈ D.edgeCarrier (owner i)) ∨
        (∃ x : {p // p ∈ D.intersectionPoints},
          x.1 ∈ D.edgeRelativeInterior (owner i) ∧
            source i ∈ Metric.sphere x.1 (controlDisks.intersectionRadius x) ∧
              source i ∈ D.edgeCarrier (owner i))
  target_on_control_boundary :
    ∀ i,
      (∃ v : V,
        v ∈ (owner i).1 ∧
          target i ∈
            Metric.sphere (D.vertexPlacement v) (controlDisks.vertexRadius v) ∧
            target i ∈ D.edgeCarrier (owner i)) ∨
        (∃ x : {p // p ∈ D.intersectionPoints},
          x.1 ∈ D.edgeRelativeInterior (owner i) ∧
            target i ∈ Metric.sphere x.1 (controlDisks.intersectionRadius x) ∧
              target i ∈ D.edgeCarrier (owner i))
  remaining_arc_covered :
    ∀ ⦃e p⦄,
      p ∈ D.edgeCarrier e →
        (∀ v : V,
          p ∉ Metric.ball (D.vertexPlacement v) (controlDisks.vertexRadius v)) →
          (∀ x : {q // q ∈ D.intersectionPoints},
            p ∉ Metric.ball x.1 (controlDisks.intersectionRadius x)) →
            ∃ i : pieceIndex, owner i = e ∧ p ∈ originalPiece i
  vertex_boundary_attached :
    ∀ ⦃v e p⦄,
      v ∈ e.1 →
        p ∈ Metric.sphere (D.vertexPlacement v) (controlDisks.vertexRadius v) →
          p ∈ D.edgeCarrier e →
            ∃! i : pieceIndex, owner i = e ∧ (source i = p ∨ target i = p)
  intersection_boundary_attached :
    ∀ ⦃x : {p // p ∈ D.intersectionPoints}⦄ ⦃e p⦄,
      x.1 ∈ D.edgeRelativeInterior e →
        p ∈ Metric.sphere x.1 (controlDisks.intersectionRadius x) →
          p ∈ D.edgeCarrier e →
            ∃! i : pieceIndex, owner i = e ∧ (source i = p ∨ target i = p)
  originalPiece_avoids_vertex_disk_interiors :
    ∀ i v,
      Disjoint (originalPiece i)
        (Metric.ball (D.vertexPlacement v) (controlDisks.vertexRadius v))
  originalPiece_avoids_intersection_disk_interiors :
    ∀ i (x : {p // p ∈ D.intersectionPoints}),
      Disjoint (originalPiece i)
        (Metric.ball x.1 (controlDisks.intersectionRadius x))
  originalPieces_pairwise_disjoint :
    ∀ ⦃i j⦄, i ≠ j → Disjoint (originalPiece i) (originalPiece j)
  tube_open : ∀ i, IsOpen (tube i)
  originalPiece_subset_tube : ∀ i, originalPiece i ⊆ tube i
  chain_endpoints : ∀ i, (chain i).source = source i ∧ (chain i).target = target i
  chain_carrier_subset_tube : ∀ i, (chain i).carrier ⊆ tube i
  chain_relativeInterior_avoids_vertex_disk_interiors :
    ∀ i v,
      Disjoint (chain i).relativeInterior
        (Metric.ball (D.vertexPlacement v) (controlDisks.vertexRadius v))
  chain_relativeInterior_avoids_intersection_disk_interiors :
    ∀ i (x : {p // p ∈ D.intersectionPoints}),
      Disjoint (chain i).relativeInterior
        (Metric.ball x.1 (controlDisks.intersectionRadius x))
  tubes_pairwise_disjoint :
    ∀ ⦃i j⦄, i ≠ j → Disjoint (tube i) (tube j)
  chain_carriers_pairwise_disjoint :
    ∀ ⦃i j⦄, i ≠ j → Disjoint (chain i).carrier (chain j).carrier
