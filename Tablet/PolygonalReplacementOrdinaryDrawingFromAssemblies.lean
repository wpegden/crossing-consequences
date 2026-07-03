import Tablet.OrdinaryPolygonalDrawing
import Tablet.PolygonalReplacementEdgeAssemblyData

open Classical
noncomputable section

-- [TABLET NODE: PolygonalReplacementOrdinaryDrawingFromAssemblies]
lemma PolygonalReplacementOrdinaryDrawingFromAssemblies {V : Type*} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (D : GeometricArcDrawing G)
    (controlDisks : PolygonalReplacementControlDiskData G D)
    (tubeChains : PolygonalReplacementTubeChainData G D controlDisks)
    (localDiskFillings :
      PolygonalReplacementLocalDiskFillingData G D controlDisks tubeChains)
    (edgeAssemblies :
      PolygonalReplacementEdgeAssemblyData G D controlDisks tubeChains
        localDiskFillings) :
    ∃ D' : OrdinaryPolygonalDrawing G,
      D'.vertexPlacement = D.vertexPlacement ∧
        D'.edgeArc = edgeAssemblies.edgeArc ∧
          ∀ ⦃p : EuclideanSpace ℝ (Fin 2)⦄,
            p ∈ D'.crossingSet →
              ∃ (x : {q // q ∈ D.intersectionPoints})
                (e f : {e : G.edgeFinset // x.1 ∈ D.edgeRelativeInterior e}),
                e ≠ f ∧
                  p ∈ (localDiskFillings.intersection_chain x e).relativeInterior ∧
                    p ∈ (localDiskFillings.intersection_chain x f).relativeInterior := by
-- BODY
  sorry
