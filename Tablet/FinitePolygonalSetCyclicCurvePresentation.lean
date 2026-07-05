import Tablet.SimpleClosedPolygonalCurve
import Tablet.PolygonalArc
import Tablet.FinitePolygonalSet
import Tablet.CyclicCurvePresentation
import Tablet.FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo

open Classical
noncomputable section

-- [TABLET NODE: FinitePolygonalSetCyclicCurvePresentation]
lemma FinitePolygonalSetCyclicCurvePresentation
    (J : SimpleClosedPolygonalCurve) (K : FinitePolygonalSet)
    (hKJ : K.carrier = J.carrier) :
    Nonempty (CyclicCurvePresentation J K) := by
-- BODY
  have points_card_two_le : 2 ≤ K.points.card :=
    FinitePolygonalSetCarrierEqSimpleClosedCurvePointsTwo J K hKJ
  have hpoints_nonempty : K.points.Nonempty := by
    exact Finset.card_pos.mp (by omega)
  have vertices_on_curve :
      ∀ p : EuclideanSpace ℝ (Fin 2), p ∈ K.points → p ∈ J.carrier := by
    intro p hp
    rw [← hKJ, K.carrier_eq]
    exact Or.inl hp
  have geometric_successor_package :
      ∃ σ : Equiv.Perm {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
        (∀ p q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
            ∃ n : ℕ, (σ^[n]) p = q) ∧
          (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
            p.1 ≠ (σ p).1) ∧
          (J.carrier =
            ⋃ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
              segment ℝ p.1 (σ p).1) ∧
          (∀ p : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points},
            ∃ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
              s ∈ K.segments ∧
                segment ℝ p.1 (σ p).1 ⊆ segment ℝ s.1 s.2) ∧
          (∀ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
            s ∈ K.segments →
              segment ℝ s.1 s.2 =
                ⋃ q : {q : {p : EuclideanSpace ℝ (Fin 2) // p ∈ K.points} //
                    segment ℝ q.1 (σ q).1 ⊆ segment ℝ s.1 s.2},
                  segment ℝ q.1.1 (σ (q.1)).1) ∧
          (∀ a b : EuclideanSpace ℝ (Fin 2),
            (∀ v : EuclideanSpace ℝ (Fin 2), v ∈ K.points →
                v ∉ openSegment ℝ a b) →
              (∀ s : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
                s ∈ K.segments →
                  ¬ ∃ p q : EuclideanSpace ℝ (Fin 2),
                    p ≠ q ∧
                      segment ℝ p q ⊆ segment ℝ a b ∩ segment ℝ s.1 s.2) →
              K.segments.sum (fun s =>
                Set.ncard (openSegment ℝ a b ∩ openSegment ℝ s.1 s.2)) =
                K.points.attach.sum fun p =>
                  Set.ncard (openSegment ℝ a b ∩ openSegment ℝ p.1 (σ p).1)) := by
    -- Remaining formalization: build σ by walking once around J.edgeArcs and
    -- cutting each polygonal edge arc at the ordered points of K.points on it.
    sorry
  rcases geometric_successor_package with
    ⟨σ, hcycle, hnondegenerate, hcarrier, hrefine, hsegrefine, hpartition⟩
  refine ⟨⟨K.points, hKJ, ?_, hpoints_nonempty, ?_, σ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rfl
  · exact vertices_on_curve
  · exact hcycle
  · exact hnondegenerate
  · exact hcarrier
  · exact hrefine
  · exact hsegrefine
  · exact hpartition
  · intro s t hs ht hst p hps hpt
    exact K.segment_intersections_listed s t hs ht hst p hps hpt
