/-
Le Chen. The large-budget terminal tail from the flat search. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SearchFullSite
public import TetrominoDeposition.Ages.SearchFullBudget
public import TetrominoDeposition.Ages.RestartSeries
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {a c C Q : ℝ}

lemma search_full_at {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r l B : ℝ}
    (h : LineInput.{v}) (hk : X.KernelInput) (hs : X.ScoreBounds a c C)
    (hc : 0 < c) (hC : 0 < C) (hu : |u| ≤ 1/4) (hr : 0 ≤ r)
    (hl : 0 < l) (hl' : l ≤ 1) (hQ : 1/l ≤ Q)
    (hB : 1 ≤ B) (ht : 4*C*(1+r) ≤ B) (hv : -(B/2) ≤ r*X.speed u)
    (hcB : 8 ≤ c*B) (hcost : 256*(Q+1)*C ≤ c^2*B) :
    X.FullTail u r l 0 B (X.speed u) := by
  intro s _ z F hF
  rcases le_or_gt z 6 with hz | hz
  · exact X.trivial_exp_bound hz _
  have hz' : 1 ≤ z := by linarith only [hz]
  have hB' := zero_le_one.trans hB
  have hzB := le_mul_of_one_le_left hB' hz'
  have ht' : C*(1+r) ≤ z*B/4 := by linarith only [ht,hzB]
  have hbox := search_box h hk hs hr hu hl hl' ht' s F
  have hcard : (F.card:ℝ) ≤ B*Q+1 := by
    refine (search_card (div_nonneg hB' hl.le) F hF).trans (add_le_add ?_ le_rfl)
    simpa only [div_eq_mul_inv,one_mul] using mul_le_mul_of_nonneg_left hQ hB'
  refine le_trans ?_ (hbox.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans
    (search_exp hc hC hB hz' hcB hcost)))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨y,hy,x,q,hq,hzq⟩
  rw [zero_mul,sub_zero] at hzq
  exact ⟨y,hy,x,q,hq,by linarith only [hzq,hv,hzB]⟩

/-- A negative reference speed is also allowed. Reserve half the budget
for centring, leaving the other half for both tilted search tests. -/
lemma search_full_lower (ha : a ∈ Ioc (0:ℝ) (1/4)) (hc : 0 < c)
    (hC : 0 < C) (hQ : 0 < Q) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r l D : ℝ},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → |u| ≤ a → -Q ≤ X.speed u →
      0 < l → l ≤ 1 → 1/l ≤ Q → 1 ≤ D → 0 ≤ r → r ≤ Q*D →
      X.FullTail u r l 0 (A*D) (X.speed u) := by
  let A := max 1 (max (2*Q^2) (max (4*C*(1+Q)) (max (8/c) (256*(Q+1)*C/c^2))))
  have hA : 1 ≤ A := le_max_left _ _
  refine ⟨A,hA,?_⟩
  intro Ω _ X u r l D h hk hs hu hv hl hl' hq hD hr hr'
  have hD' := zero_le_one.trans hD
  have hB := le_mul_of_one_le_right (zero_le_one.trans hA) hD
  refine search_full_at h hk hs hc hC (hu.trans ha.2) hr hl hl' hq (hA.trans hB) ?_ ?_ ?_ ?_
  · have ht : 4*C*(1+Q) ≤ A := by simp [A,le_max_iff]
    have ht' : 1+r ≤ (1+Q)*D := by linarith only [hD,hr']
    refine (mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 4*C)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht hD'
  · have hq' : 2*Q^2 ≤ A := by simp [A,le_max_iff]
    linarith only [mul_le_mul_of_nonneg_right hq' hD',mul_le_mul_of_nonneg_left hv hr,
      mul_le_mul_of_nonneg_right hr' hQ.le]
  · exact (div_le_iff₀' hc).mp ((show 8/c ≤ A by simp [A,le_max_iff]).trans hB)
  · exact (div_le_iff₀' (pow_pos hc 2)).mp
      ((show 256*(Q+1)*C/c^2 ≤ A by simp [A,le_max_iff]).trans hB)

lemma search_full (ha : a ∈ Ioc (0:ℝ) (1/4)) (hc : 0 < c) (hC : 0 < C) (hQ : 0 < Q) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω} {u r l D : ℝ},
      LineInput.{v} → X.KernelInput → X.ScoreBounds a c C → |u| ≤ a → 0 ≤ X.speed u →
      0 < l → l ≤ 1 → 1/l ≤ Q → 1 ≤ D → 0 ≤ r → r ≤ Q*D →
      X.FullTail u r l 0 (A*D) (X.speed u) := by
  obtain ⟨A,hA,ht⟩ := search_full_lower.{v} ha hc hC hQ
  refine ⟨A,hA,?_⟩
  intro Ω _ X u r l D h hk hs hu hv
  exact ht h hk hs hu ((neg_nonpos.mpr hQ.le).trans hv)

end TetrominoDeposition.Ages.Diagram
