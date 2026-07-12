import Tablet.ComplementComponent
import Tablet.OpenConnectedComponentPolygonallyConnected
import Tablet.PolygonalArc
import Tablet.PolygonalPath
import Tablet.PolygonalPathToPolygonalArc
import Tablet.PolygonallyPathConnected

open Classical
noncomputable section

-- [TABLET NODE: IsolatedBranchComponentBypass]
lemma IsolatedBranchComponentBypass
    (U C Forbidden : Set (EuclideanSpace ℝ (Fin 2)))
    (a b : EuclideanSpace ℝ (Fin 2)) :
    a ≠ b →
      IsOpen U →
        ComplementComponent Uᶜ C →
          a ∈ C →
            b ∈ C →
              U ∩ Forbidden =
                (∅ : Set (EuclideanSpace ℝ (Fin 2))) →
                ∃ Γ : PolygonalArc,
                  Γ.source = a ∧
                    Γ.target = b ∧
                      Γ.carrier ⊆ U ∧
                        Γ.relativeInterior ∩ Forbidden =
                          (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
-- BODY
  intro hab hU hcomp ha hb hdisj
  have hpathconn : PolygonallyPathConnected C :=
    OpenConnectedComponentPolygonallyConnected U C hU hcomp
  rcases hpathconn ha hb with ⟨γ, hγsource, hγtarget, hγcarrierC⟩
  have hγst : γ.source ≠ γ.target := by
    intro hst
    exact hab (by rw [← hγsource, ← hγtarget, hst])
  rcases PolygonalPathToPolygonalArc γ hγst with
    ⟨Γ, hΓsource, hΓtarget, hΓcarrierγ⟩
  have hCU : C ⊆ U := by
    intro x hx
    simpa using hcomp.2.1 hx
  have hΓcarrierU : Γ.carrier ⊆ U := by
    intro x hx
    exact hCU (hγcarrierC (hΓcarrierγ hx))
  refine ⟨Γ, ?_, ?_, hΓcarrierU, ?_⟩
  · simpa [hγsource] using hΓsource
  · simpa [hγtarget] using hΓtarget
  · ext x
    constructor
    · rintro ⟨hxrel, hxForbidden⟩
      have hxcarrier : x ∈ Γ.carrier := by
        rw [Γ.relativeInterior_eq] at hxrel
        exact hxrel.1
      have hxUF : x ∈ U ∩ Forbidden :=
        ⟨hΓcarrierU hxcarrier, hxForbidden⟩
      rw [hdisj] at hxUF
      cases hxUF
    · intro hxempty
      cases hxempty
