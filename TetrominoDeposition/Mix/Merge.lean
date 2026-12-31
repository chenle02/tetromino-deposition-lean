/-
Le Chen. The seven clauses of T:mix-order can be proved one at a time: a smaller c, a larger
C, a later first age and a smaller range of slopes weaken every clause. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Mix.OrderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

universe u

variable {c C s h c' C' s' h' : ℝ}

/-- A two-sided bound by a nonnegative scale survives a wider pair of constants. -/
lemma widen {x r : ℝ} (hc : c' ≤ c) (hC : C ≤ C') (hr : 0 ≤ r)
    (b : c * r ≤ x ∧ x ≤ C * r) : c' * r ≤ x ∧ x ≤ C' * r :=
  ⟨(mul_le_mul_of_nonneg_right hc hr).trans b.1, b.2.trans (mul_le_mul_of_nonneg_right hC hr)⟩

lemma Clause1.weaken (hc : c' ≤ c) (hC : C ≤ C') (k : Clause1.{u} c C) : Clause1.{u} c' C' := by
  intro α S _ P _ N B hm H hH t
  have ha : (0 : ℝ) ≤ α := α.2.1
  exact ⟨(k α S P N B hm H hH t).1, widen hc hC (by positivity) (k α S P N B hm H hH t).2⟩

lemma Clause2.weaken (hc : c' ≤ c) (hC : C ≤ C') (k : Clause2.{u} c C) : Clause2.{u} c' C' :=
  fun α S _ P _ G hG t =>
    ⟨(k α S P G hG t).1, widen hc hC (by positivity) (k α S P G hG t).2⟩

lemma Clause3.weaken (hc : c' ≤ c) (hC : C ≤ C') (hh : h' ≤ h) (k : Clause3.{u} c C h) :
    Clause3.{u} c' C' h' := by
  intro α
  obtain ⟨g, hg, b⟩ := k α
  exact ⟨g, hg, fun v hv => widen hc hC (sq_nonneg v) (b v (hv.trans hh))⟩

lemma Clause4.weaken (hc : c' ≤ c) (hC : C ≤ C') (hh : h' ≤ h) (k : Clause4.{u} c C h) :
    Clause4.{u} c' C' h' := by
  intro α hα
  obtain ⟨v, hv, b⟩ := k α hα
  refine ⟨v, hv, fun z hz => ?_⟩
  have q := b z (hz.trans hh)
  rw [mul_assoc, mul_assoc] at q ⊢
  exact widen hc hC (by positivity) q

lemma Clause5.weaken (hc : c' ≤ c) (hC : C ≤ C') (hs : s ≤ s') (k : Clause5.{u} c C s) :
    Clause5.{u} c' C' s' := by
  intro α
  obtain ⟨g, hg, b⟩ := k α
  refine ⟨g, hg, fun S _ P _ G hG t ht => ?_⟩
  have q := b S P G hG t (hs.trans ht)
  exact ⟨widen hc hC (by positivity) q.1, widen hc hC (by positivity) q.2⟩

lemma Clause6.weaken (hc : c' ≤ c) (hC : C ≤ C') (h0 : 0 ≤ C') (hs : s ≤ s')
    (k : Clause6.{u} c C s) : Clause6.{u} c' C' s' := by
  intro α
  obtain ⟨g, hg, b⟩ := k α
  refine ⟨g, hg, fun S _ P _ G hG t ht a ha => (b S P G hG t (hs.trans ht) a ha).trans ?_⟩
  refine (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h0)
  exact mul_le_mul_of_nonneg_right (neg_le_neg hc) ha.le

lemma Clause7.weaken (hs : s ≤ s') (k : Clause7.{u} s) : Clause7.{u} s' := by
  intro q hq
  obtain ⟨lo, hi, hl, hh, b⟩ := k q hq
  refine ⟨lo, hi, hl, hh, fun α => ?_⟩
  obtain ⟨g, hg, b⟩ := b α
  exact ⟨g, hg, fun S _ P _ G hG t ht => b S P G hG t (hs.trans ht)⟩

/-- T:mix-order from the seven clauses, each with constants of its own. -/
theorem mixOrder_of (models : ∀ α : unitInterval, ModelsExist.{u} α)
    (k1 : ∃ c C, 0 < c ∧ Clause1.{u} c C) (k2 : ∃ c C, 0 < c ∧ Clause2.{u} c C)
    (k3 : ∃ c C h, 0 < c ∧ 0 < h ∧ Clause3.{u} c C h)
    (k4 : ∃ c C h, 0 < c ∧ 0 < h ∧ Clause4.{u} c C h)
    (k5 : ∃ c C s, 0 < c ∧ Clause5.{u} c C s) (k6 : ∃ c C s, 0 < c ∧ Clause6.{u} c C s)
    (k7 : ∃ s, Clause7.{u} s) : MixOrderTarget.{u} := by
  obtain ⟨c1, C1, p1, k1⟩ := k1
  obtain ⟨c2, C2, p2, k2⟩ := k2
  obtain ⟨c3, C3, h3, p3, q3, k3⟩ := k3
  obtain ⟨c4, C4, h4, p4, q4, k4⟩ := k4
  obtain ⟨c5, C5, s5, p5, k5⟩ := k5
  obtain ⟨c6, C6, s6, p6, k6⟩ := k6
  obtain ⟨s7, k7⟩ := k7
  obtain ⟨c, hc, a1, a2, a3, a4, a5, a6⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c1 ∧ c ≤ c2 ∧ c ≤ c3 ∧ c ≤ c4 ∧
      c ≤ c5 ∧ c ≤ c6 :=
    ⟨min c1 (min c2 (min c3 (min c4 (min c5 c6)))), by simp [*], by simp⟩
  obtain ⟨C, hC, b1, b2, b3, b4, b5, b6⟩ : ∃ C : ℝ, c < C ∧ C1 ≤ C ∧ C2 ≤ C ∧ C3 ≤ C ∧ C4 ≤ C ∧
      C5 ≤ C ∧ C6 ≤ C :=
    ⟨max (c+1) (max C1 (max C2 (max C3 (max C4 (max C5 C6))))), by simp, by simp⟩
  obtain ⟨t, ht, d5, d6, d7⟩ : ∃ t : ℝ, 1 ≤ t ∧ s5 ≤ t ∧ s6 ≤ t ∧ s7 ≤ t :=
    ⟨max 1 (max s5 (max s6 s7)), by simp, by simp⟩
  exact ⟨models, c, C, t, min h3 h4, hc, hC, ht, lt_min q3 q4, k1.weaken a1 b1, k2.weaken a2 b2,
    k3.weaken a3 b3 (min_le_left _ _), k4.weaken a4 b4 (min_le_right _ _), k5.weaken a5 b5 d5,
    k6.weaken a6 b6 (hc.trans hC).le d6, k7.weaken d7⟩

end TetrominoDeposition.Mix
