import Tablet.Preamble

open Classical
noncomputable section

universe u

-- [TABLET NODE: PolygonalReplacementResidualPieceSkeletonData]
structure PolygonalReplacementResidualPieceSkeletonData {V : Type u} [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet]
    (sourceBoundaryParam targetBoundaryParam : G.edgeFinset → Set.Icc (0 : ℝ) 1) where
-- BODY
  retainedIntervals : G.edgeFinset → List (Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1)
  pieceIndex : Type u
  pieceIndex_fintype : Fintype pieceIndex
  owner : pieceIndex → G.edgeFinset
  sourceParam : pieceIndex → Set.Icc (0 : ℝ) 1
  targetParam : pieceIndex → Set.Icc (0 : ℝ) 1
  edgePieceOrder : G.edgeFinset → List pieceIndex
  edgePieceOrder_nonempty : ∀ e, (edgePieceOrder e).length ≠ 0
  edgePieceOrder_nodup : ∀ e, (edgePieceOrder e).Nodup
  edgePieceOrder_owner_iff :
    ∀ e i, i ∈ edgePieceOrder e ↔ owner i = e
  edgePieceOrder_length_eq_retainedIntervals_length :
    ∀ e, (edgePieceOrder e).length = (retainedIntervals e).length
  edgePieceOrder_matches_retainedIntervals :
    ∀ e n (hn : n < (edgePieceOrder e).length),
      (retainedIntervals e)[n]? =
        some (sourceParam ((edgePieceOrder e)[n]),
          targetParam ((edgePieceOrder e)[n]))
  sourceParam_lt_targetParam : ∀ i, sourceParam i < targetParam i
  edgePieceOrder_first_sourceParam :
    ∀ e i,
      (edgePieceOrder e).head? = some i →
        sourceParam i = sourceBoundaryParam e
  edgePieceOrder_last_targetParam :
    ∀ e i,
      (edgePieceOrder e).getLast? = some i →
        targetParam i = targetBoundaryParam e
  edgePieceOrder_consecutive_param_order :
    ∀ e n (hn : n + 1 < (edgePieceOrder e).length),
      targetParam ((edgePieceOrder e)[n]) <
        sourceParam ((edgePieceOrder e)[n + 1])
