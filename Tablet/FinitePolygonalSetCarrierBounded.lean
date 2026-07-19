import Tablet.FinitePolygonalSet

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCarrierBounded]
lemma FinitePolygonalSetCarrierBounded
    (K : FinitePolygonalSet) : Bornology.IsBounded K.carrier := by
-- BODY
  have hpoints : Bornology.IsBounded
      (K.points : Set (EuclideanSpace ℝ (Fin 2))) :=
    K.points.finite_toSet.isBounded
  have hsegments : Bornology.IsBounded
      (⋃ s : {s // s ∈ K.segments}, segment ℝ s.1.1 s.1.2) := by
    rw [Bornology.isBounded_iUnion]
    intro s
    rw [← convexHull_pair]
    exact isBounded_convexHull.mpr
      ((Set.finite_singleton s.1.2).insert s.1.1).isBounded
  rw [K.carrier_eq]
  exact hpoints.union hsegments
