import Tablet.FiniteWalkCycleErasure
import Tablet.PolygonalArc
import Tablet.PolygonalPath
import Tablet.PolygonalPathRawStraightLineComplexExists
import Tablet.PolygonalPathStraightLineComplexOfRaw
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
  intro hst
  rcases PolygonalPathRawStraightLineComplexExists γ with ⟨R⟩
  rcases PolygonalPathStraightLineComplexOfRaw γ R hst with ⟨C⟩
  exact PolygonalPathStraightLineComplexToArc γ C
