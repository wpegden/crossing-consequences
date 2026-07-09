import Tablet.PolygonalArc
import Tablet.PolygonalSideStrips

open Classical
noncomputable section

-- [TABLET NODE: PolygonalSideStripsReverseOfSameCarrier]
lemma PolygonalSideStripsReverseOfSameCarrier (γ δ : PolygonalArc)
    (S : PolygonalSideStrips γ) :
    δ.carrier = γ.carrier →
      δ.source = γ.target →
        δ.target = γ.source →
          ∃ T : PolygonalSideStrips δ,
            T.leftStrip = S.rightStrip ∧ T.rightStrip = S.leftStrip := by
-- BODY
  sorry
