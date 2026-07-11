import Mathlib.Tactic
import Tablet.PolygonalSideStrips

open Classical
noncomputable section

-- [TABLET NODE: ArcCrossingLocalSideApproaches]
lemma ArcCrossingLocalSideApproaches
    (K : Set (EuclideanSpace ℝ (Fin 2))) (γ : PolygonalArc)
    (S : PolygonalSideStrips γ)
    (a x : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    0 < ε →
      Disjoint S.collar (K ∩ {z | ε / 2 ≤ dist z a}) →
        x ∈ γ.relativeInterior →
          ε ≤ dist x a →
            (∀ r > 0, ∃ y,
              y ∈ S.leftStrip ∧ y ∈ Metric.ball x r ∧
                y ∈ (K ∪ γ.carrier)ᶜ) ∧
            (∀ r > 0, ∃ y,
              y ∈ S.rightStrip ∧ y ∈ Metric.ball x r ∧
                y ∈ (K ∪ γ.carrier)ᶜ) := by
-- BODY
  intro hε hdisj hxrel hxaway
  have hxleft : x ∈ closure S.leftStrip :=
    S.relativeInterior_subset_closure_left hxrel
  have hxright : x ∈ closure S.rightStrip :=
    S.relativeInterior_subset_closure_right hxrel
  have hquarter_pos : 0 < ε / 4 := by positivity
  constructor
  · intro r hr
    let ρ : ℝ := min r (ε / 4)
    have hρpos : 0 < ρ := lt_min hr hquarter_pos
    rcases (Metric.mem_closure_iff.mp hxleft ρ hρpos) with ⟨y, hyS, hydist⟩
    have hyr : y ∈ Metric.ball x r := by
      simpa [Metric.mem_ball, dist_comm] using
        (lt_of_lt_of_le hydist (min_le_left r (ε / 4)))
    have hyclose : dist x y < ε / 4 :=
      lt_of_lt_of_le hydist (min_le_right r (ε / 4))
    have hyfar : ε / 2 ≤ dist y a := by
      have htri : dist x a ≤ dist x y + dist y a := dist_triangle x y a
      linarith
    have hyK : y ∉ K := by
      intro hyKmem
      have hycollar : y ∈ S.collar := S.left_subset_collar hyS
      have hyKfar : y ∈ K ∩ {z | ε / 2 ≤ dist z a} := ⟨hyKmem, hyfar⟩
      exact (Set.disjoint_left.mp hdisj hycollar) hyKfar
    have hyγ : y ∉ γ.carrier :=
      Set.disjoint_left.mp S.left_disjoint_arc hyS
    refine ⟨y, hyS, hyr, ?_⟩
    intro hyUnion
    exact hyUnion.elim hyK hyγ
  · intro r hr
    let ρ : ℝ := min r (ε / 4)
    have hρpos : 0 < ρ := lt_min hr hquarter_pos
    rcases (Metric.mem_closure_iff.mp hxright ρ hρpos) with ⟨y, hyS, hydist⟩
    have hyr : y ∈ Metric.ball x r := by
      simpa [Metric.mem_ball, dist_comm] using
        (lt_of_lt_of_le hydist (min_le_left r (ε / 4)))
    have hyclose : dist x y < ε / 4 :=
      lt_of_lt_of_le hydist (min_le_right r (ε / 4))
    have hyfar : ε / 2 ≤ dist y a := by
      have htri : dist x a ≤ dist x y + dist y a := dist_triangle x y a
      linarith
    have hyK : y ∉ K := by
      intro hyKmem
      have hycollar : y ∈ S.collar := S.right_subset_collar hyS
      have hyKfar : y ∈ K ∩ {z | ε / 2 ≤ dist z a} := ⟨hyKmem, hyfar⟩
      exact (Set.disjoint_left.mp hdisj hycollar) hyKfar
    have hyγ : y ∉ γ.carrier :=
      Set.disjoint_left.mp S.right_disjoint_arc hyS
    refine ⟨y, hyS, hyr, ?_⟩
    intro hyUnion
    exact hyUnion.elim hyK hyγ
