import Tablet.FiniteWalkCycleErasure
import Tablet.PolygonalArc
import Tablet.PolygonalPath
import Tablet.PolygonalPathStraightLineComplexToArc

open Classical
noncomputable section

-- [TABLET NODE: PolygonalPathToPolygonalArc]
lemma PolygonalPathToPolygonalArc (γ : PolygonalPath) :
    γ.source ≠ γ.target →
      ∃ Γ : PolygonalArc,
        Γ.source = γ.source ∧
          Γ.target = γ.target ∧
            Γ.carrier ⊆ γ.carrier := by
-- BODY
  sorry
