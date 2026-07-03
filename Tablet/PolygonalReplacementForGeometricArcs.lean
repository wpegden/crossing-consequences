import Tablet.GeometricArcDrawing
import Tablet.PolygonalReplacementControlDisks
import Tablet.PolygonalReplacementTubeChains
import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.PolygonalReplacementLocalDiskFillings
import Tablet.PolygonalReplacementCrossingNumberFromLocalSum

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementForGeometricArcs]
lemma PolygonalReplacementForGeometricArcs {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G) :
    ∃ D' : OrdinaryPolygonalDrawing G,
      D'.crossingSet.card ≤ D.localPairCount ∧
        CrossingNumber G ≤ D.localPairCount := by
-- BODY
  obtain ⟨D', hsum⟩ :
      ∃ D' : OrdinaryPolygonalDrawing G,
        D'.crossingSet.card ≤
          D.intersectionPoints.sum (fun p =>
            Nat.choose (((Finset.univ : Finset G.edgeFinset).filter
              (fun e => p ∈ D.edgeRelativeInterior e)).card) 2) := by
    obtain ⟨controlDisks⟩ := PolygonalReplacementControlDisks G D
    have hVertexRadii : ∀ v, 0 < controlDisks.vertexRadius v :=
      controlDisks.vertexRadius_pos
    have hIntersectionRadii :
        ∀ x, 0 < controlDisks.intersectionRadius x :=
      controlDisks.intersectionRadius_pos
    obtain ⟨tubeChains⟩ :=
      PolygonalReplacementTubeChains G D controlDisks
    have hTubeNoCrossings :
        ∀ ⦃i j : tubeChains.pieceIndex⦄, i ≠ j →
          Disjoint (tubeChains.chain i).carrier (tubeChains.chain j).carrier :=
      tubeChains.chain_carriers_pairwise_disjoint
    obtain ⟨localDiskFillings⟩ :=
      PolygonalReplacementLocalDiskFillings G D controlDisks tubeChains
    have hVertexSpokeNoCrossings :=
      localDiskFillings.vertex_spokes_same_vertex_disjoint
    have hIntersectionDiskPairBound :=
      localDiskFillings.intersection_chains_pairwise_at_most_one
    sorry
  exact ⟨D', PolygonalReplacementCrossingNumberFromLocalSum G D D' hsum⟩
