import Tablet.GeometricArcDrawing
import Tablet.PolygonalReplacementControlDisks
import Tablet.PolygonalReplacementTubeChains
import Tablet.EndpointFixedPolygonalDiskFilling
import Tablet.PolygonalReplacementLocalDiskFillings
import Tablet.PolygonalReplacementEdgeAssemblies
import Tablet.PolygonalReplacementOrdinaryDrawingFromAssemblies
import Tablet.CrossingInjectionIntoBranchPairs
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
    obtain ⟨edgeAssemblies⟩ :=
      PolygonalReplacementEdgeAssemblies G D controlDisks tubeChains
        localDiskFillings
    have hAssembledEdgeSource :
        ∀ e, (edgeAssemblies.edgeArc e).source = D.edgeSource e :=
      edgeAssemblies.edgeArc_source
    have hAssembledEdgeTarget :
        ∀ e, (edgeAssemblies.edgeArc e).target = D.edgeTarget e :=
      edgeAssemblies.edgeArc_target
    have hAssembledEdgeLocalization :
        ∀ ⦃e : G.edgeFinset⦄ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
          p ∈ (edgeAssemblies.edgeArc e).relativeInterior →
            (∃ (v : V) (hve : v ∈ e.1),
              p ∈
                (localDiskFillings.vertex_spoke v ⟨e, hve⟩).carrier) ∨
            (∃ i : tubeChains.pieceIndex,
              tubeChains.owner i = e ∧ p ∈ (tubeChains.chain i).carrier) ∨
            (∃ (x : {q // q ∈ D.intersectionPoints})
                (hxe : x.1 ∈ D.edgeRelativeInterior e),
              p ∈
                (localDiskFillings.intersection_chain x ⟨e, hxe⟩).carrier) :=
      edgeAssemblies.edgeArc_relativeInterior_localized
    have hVertexSpokeNoCrossings :=
      localDiskFillings.vertex_spokes_same_vertex_disjoint
    have hIntersectionDiskPairBound :=
      localDiskFillings.intersection_chains_pairwise_at_most_one
    have hLocalBranchPairCounting :
        ∀ (x : {p // p ∈ D.intersectionPoints})
          (S : Finset (EuclideanSpace ℝ (Fin 2)))
          (branchPair :
            EuclideanSpace ℝ (Fin 2) →
              (⊤ : SimpleGraph
                {e : G.edgeFinset // x.1 ∈ D.edgeRelativeInterior e}).edgeFinset),
          Set.InjOn branchPair (↑S : Set (EuclideanSpace ℝ (Fin 2))) →
            S.card ≤
              Nat.choose (((Finset.univ : Finset G.edgeFinset).filter
                (fun e => x.1 ∈ D.edgeRelativeInterior e)).card) 2 := by
      intro x S branchPair hinj
      exact CrossingInjectionIntoBranchPairs G D x S branchPair hinj
    obtain ⟨Dpoly, hDpoly_vertexPlacement, hDpoly_edgeArc,
        hDpoly_crossings_localized⟩ :=
      PolygonalReplacementOrdinaryDrawingFromAssemblies G D controlDisks
        tubeChains localDiskFillings edgeAssemblies
    refine ⟨Dpoly, ?_⟩
    sorry
  exact ⟨D', PolygonalReplacementCrossingNumberFromLocalSum G D D' hsum⟩
