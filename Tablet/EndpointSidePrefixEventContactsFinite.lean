import Tablet.Preamble

open Classical
noncomputable section

-- [TABLET NODE: EndpointSidePrefixEventContactsFinite]
lemma EndpointSidePrefixEventContactsFinite
    (X : Set (EuclideanSpace ℝ (Fin 2)))
    (XA : Finset (EuclideanSpace ℝ (Fin 2)))
    (radius : EuclideanSpace ℝ (Fin 2) → ℝ) :
    X ⊆
        ⋃ p ∈ (XA : Set (EuclideanSpace ℝ (Fin 2))),
          Metric.ball p (radius p) →
      (∀ p, p ∈ XA →
        (X ∩ Metric.ball p (radius p)).Subsingleton) →
      X.Finite := by
-- BODY
  intro hcover hone
  have hfinite :
      (⋃ p ∈ (XA : Set (EuclideanSpace ℝ (Fin 2))),
        X ∩ Metric.ball p (radius p)).Finite :=
    XA.finite_toSet.biUnion (fun p hp => (hone p hp).finite)
  apply hfinite.subset
  intro z hz
  have hzcover := hcover hz
  simp only [Set.mem_iUnion] at hzcover ⊢
  rcases hzcover with ⟨p, hpXA, hpball⟩
  exact ⟨p, ⟨hpXA, hz, hpball⟩⟩
