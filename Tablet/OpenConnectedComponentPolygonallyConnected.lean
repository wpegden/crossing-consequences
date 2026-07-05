import Tablet.ComplementComponent
import Tablet.ComponentSegmentInOpenBall
import Tablet.PolygonalPath
import Tablet.PolygonalPathConstant
import Tablet.PolygonalPathExtendSegment
import Tablet.PolygonalPathSegment
import Tablet.PolygonallyPathConnected

-- [TABLET NODE: OpenConnectedComponentPolygonallyConnected]
lemma OpenConnectedComponentPolygonallyConnected
    (U C : Set (EuclideanSpace ℝ (Fin 2))) :
    IsOpen U → ComplementComponent Uᶜ C → PolygonallyPathConnected C := by
-- BODY
  intro hU hcomp
  classical
  let Reach :=
    fun a b : EuclideanSpace ℝ (Fin 2) =>
      ∃ γ : PolygonalPath, γ.source = a ∧ γ.target = b ∧ γ.carrier ⊆ C
  have start_reach :
      ∀ ⦃a : EuclideanSpace ℝ (Fin 2)⦄, a ∈ C → Reach a a := by
    intro a ha
    rcases PolygonalPathConstant a with ⟨γ, hsrc, htgt, hcarrier⟩
    refine ⟨γ, hsrc, htgt, ?_⟩
    intro x hx
    rw [hcarrier] at hx
    exact hx ▸ ha
  have extend_reach :
      ∀ ⦃a y z : EuclideanSpace ℝ (Fin 2)⦄,
        Reach a y → segment ℝ y z ⊆ C → Reach a z := by
    intro a y z hreach hseg
    rcases hreach with ⟨γ, hsrc, htgt, hcarrier⟩
    rcases PolygonalPathExtendSegment C γ z hcarrier (by
      intro x hx
      exact hseg (by simpa [htgt] using hx)) with ⟨η, hηsrc, hηtgt, hηcarrier⟩
    exact ⟨η, hsrc ▸ hηsrc, hηtgt, hηcarrier⟩
  have local_extend :
      ∀ ⦃a y : EuclideanSpace ℝ (Fin 2)⦄, y ∈ C → Reach a y →
        ∃ r : ℝ, 0 < r ∧
          ∀ z : EuclideanSpace ℝ (Fin 2), z ∈ Metric.ball y r →
            z ∈ C ∧ Reach a z := by
    intro a y hy hreach
    have hCU : C ⊆ (Uᶜ)ᶜ := hcomp.2.1
    have hyU : y ∈ U := by
      simpa using hCU hy
    rcases Metric.isOpen_iff.mp hU y hyU with ⟨r, hrpos, hball⟩
    refine ⟨r, hrpos, ?_⟩
    intro z hz
    have hsegC : segment ℝ y z ⊆ C :=
      ComponentSegmentInOpenBall U C y z r hcomp hy hz hball
    exact ⟨hsegC (right_mem_segment ℝ y z), extend_reach hreach hsegC⟩
  sorry
