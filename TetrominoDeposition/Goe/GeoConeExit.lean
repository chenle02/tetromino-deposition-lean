/-
Le Chen. ConeModulus, fifth part: the cost of a wrong exit in the stationary model. At a
parameter x > 0 large against the offset, the best path seldom starts along the bottom, and at
-x seldom along the left side. The point may be any corner inside the rectangle of the model.
-/
module

public import TetrominoDeposition.Goe.GeoTail.Curve
public import TetrominoDeposition.Goe.GeoTail.Mirror
public import TetrominoDeposition.Goe.GeoConeThin
public import TetrominoDeposition.Goe.GeoConeEmbed
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

lemma root_le {P : ℝ≥0∞} {y : ℝ} (h : P ^ 2 ≤ ENNReal.ofReal (Real.exp (-(2 * y)))) :
    P ≤ ENNReal.ofReal (Real.exp (-y)) := by
  by_contra hn
  have a := ENNReal.pow_lt_pow_left two_ne_zero (not_le.1 hn)
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul] at a
  refine absurd h (not_le.2 ?_)
  convert a using 4
  push_cast; ring

/-- The curvature at a parameter that is large against the offset. -/
lemma curve_large {M N x y : ℝ} (M0 : 0 ≤ M) (N0 : 0 ≤ N) (hx : 0 < x ∧ x ≤ 1 / 10)
    (h : |6 * N - 12 * M| ≤ (M + N) * x / 8) :
    (x / 2 ≤ y → y ≤ x → (M + N) * x / 8 ≤ curve M N y) ∧
      (-x ≤ y → y ≤ -(x / 2) → curve M N y ≤ -((M + N) * x / 8)) := by
  have c := curve_zero M N
  have h := abs_le.1 h
  constructor <;> intro h₁ h₂
  · have g := curve_gain M0 N0 (x := 0) (y := y) (by norm_num) (by linarith [hx.1])
      (by linarith [hx.2])
    have := mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (M + N) / 2)
    linarith [h.1]
  · have g := curve_gain M0 N0 (x := y) (y := 0) (by linarith [hx.2]) (by linarith [hx.1])
      (by norm_num)
    have := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ (M + N) / 2)
    linarith [h.2]

/-- **The exit along the bottom** at a positive parameter. -/
theorem exit_bottom {m' n' : ℕ} (hm : m' ≤ m) (hn : n' ≤ n) {x : ℝ} (hx : 0 < x ∧ x ≤ 1 / 10)
    (h : |6 * ((n' : ℝ) + 1) - 12 * ((m' : ℝ) + 1)| ≤ ((m' : ℝ) + 1 + (n' + 1)) * x / 8) :
    model m n (labelRatio x) (keepRatio x) (1 / 2) {ω | height (noBot ω) (m' + 1) (n' + 1) ≤
        height (noLeft ω) (m' + 1) (n' + 1)} ≤
      ENNReal.ofReal (Real.exp (-(((m' : ℝ) + 1 + (n' + 1)) * x ^ 3 / 256))) := by
  have near (y : ℝ) (h₁ : 0 ≤ y) (h₂ : y ≤ x) : |y| ≤ 1 / 10 := by
    rw [abs_of_nonneg h₁]; linarith [hx.2]
  have hl := labelRatio_mem (near x hx.1.le le_rfl)
  have hk := keepRatio_mem (near x hx.1.le le_rfl)
  have hl' := labelRatio_mem (near (x - x / 4) (by linarith [hx.1]) (by linarith [hx.1]))
  let A : Set (Slot m' n' → ℕ) := {ω | height (noBot ω) (m' + 1) (n' + 1) ≤
    height (noLeft ω) (m' + 1) (n' + 1)}
  have e₁ : model m n (labelRatio x) (keepRatio x) (1 / 2) {ω | height (noBot ω) (m' + 1) (n' + 1) ≤
      height (noLeft ω) (m' + 1) (n' + 1)} =
      model m' n' (labelRatio x) (keepRatio x) (1 / 2) A := by
    rw [← model_embed hm hn ⟨hl.1.le, hl.2⟩ ⟨hk.1.le, hk.2⟩ (by norm_num),
      Measure.map_apply (measurable_of_countable _) A.to_countable.measurableSet]
    congr 1; ext ω
    simp only [A, mem_preimage, mem_ofPred_eq, noLeft_embed, noBot_embed]
    rw [height_embed hm hn _ _ _ le_rfl le_rfl, height_embed hm hn _ _ _ le_rfl le_rfl]
  rw [e₁]
  have e₂ : model m' n' (labelRatio x) (keepRatio x) (1 / 2) A ≤
      mixedModel m' n' (x - x / 4) x A := by
    unfold mixedModel model
    refine thin (fun l => l.isLeft) (s := Real.exp (-(x / 4)))
      ⟨(Real.exp_pos _).le, by rw [Real.exp_lt_one_iff]; linarith [hx.1]⟩ (fun l => ?_)
      (fun l hl => ?_) (fun l hl => ?_) A fun y y' h₁ h₂ => ?_
    · rcases l with l | l | l
      exacts [⟨hl'.1.le, hl'.2⟩, ⟨hk.1.le, hk.2⟩, by norm_num [ratio]]
    · rcases l with l | l | l
      · change labelRatio x = labelRatio (x - x / 4) * _
        rw [labelRatio, labelRatio, mul_assoc, ← Real.exp_add]; congr 2; ring
      all_goals simp at hl
    · rcases l with l | l | l
      · simp at hl
      all_goals rfl
    · simp only [A, mem_ofPred_eq]
      have a : noBot y = noBot y' := by
        funext l
        rcases l with l | l
        · rfl
        · exact h₂ _ (by simp)
      have c := height_mono (x := noLeft y) (y := noLeft y') (fun l => by
        rcases l with l | l | l
        exacts [h₁ _, le_rfl, h₁ _]) (m' + 1) (n' + 1)
      rw [a]
      exact fun h => h.trans c
  refine e₂.trans (root_le ((bottom_first (x := x) (r := x / 4) (by linarith [hx.1])
    (near x hx.1.le le_rfl) (near _ (by linarith [hx.1]) (by linarith [hx.1]))
    (near _ (by linarith [hx.1]) (by linarith [hx.1]))).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 ?_))))
  have p := pot_second (m := (m' : ℝ) + 1) (n := (n' : ℝ) + 1) (x := x) (r := x / 4)
    (k := ((m' : ℝ) + 1 + (n' + 1)) * x / 8) (by linarith [hx.1]) (by linarith [hx.1]) hx.2
    fun y hy => (curve_large (by positivity) (by positivity) hx h).1 (by linarith [hy.1]) hy.2
  refine p.trans (le_of_eq ?_)
  ring

lemma pot_neg (m n x : ℝ) : pot (-m) (-n) x = -pot m n x := by unfold pot; ring

lemma curve_neg (m n x : ℝ) : curve (-m) (-n) x = -curve m n x := by unfold curve; ring

/-- **The exit along the left side** at a negative parameter. -/
theorem exit_left {m' n' : ℕ} (hm : m' ≤ m) (hn : n' ≤ n) {x : ℝ} (hx : 0 < x ∧ x ≤ 1 / 10)
    (h : |6 * ((n' : ℝ) + 1) - 12 * ((m' : ℝ) + 1)| ≤ ((m' : ℝ) + 1 + (n' + 1)) * x / 8) :
    model m n (labelRatio (-x)) (keepRatio (-x)) (1 / 2)
        {ω | height (noLeft ω) (m' + 1) (n' + 1) ≤ height (noBot ω) (m' + 1) (n' + 1)} ≤
      ENNReal.ofReal (Real.exp (-(((m' : ℝ) + 1 + (n' + 1)) * x ^ 3 / 256))) := by
  have near (y : ℝ) (h₁ : -x ≤ y) (h₂ : y ≤ 0) : |y| ≤ 1 / 10 := by
    rw [abs_of_nonpos h₂]; linarith [hx.2]
  have hl := labelRatio_mem (near (-x) le_rfl (by linarith [hx.1]))
  have hk := keepRatio_mem (near (-x) le_rfl (by linarith [hx.1]))
  have hk' := keepRatio_mem (near (-x + x / 4) (by linarith [hx.1]) (by linarith [hx.1]))
  let A : Set (Slot m' n' → ℕ) := {ω | height (noLeft ω) (m' + 1) (n' + 1) ≤
    height (noBot ω) (m' + 1) (n' + 1)}
  have e₁ : model m n (labelRatio (-x)) (keepRatio (-x)) (1 / 2)
      {ω | height (noLeft ω) (m' + 1) (n' + 1) ≤ height (noBot ω) (m' + 1) (n' + 1)} =
      model m' n' (labelRatio (-x)) (keepRatio (-x)) (1 / 2) A := by
    rw [← model_embed hm hn ⟨hl.1.le, hl.2⟩ ⟨hk.1.le, hk.2⟩ (by norm_num),
      Measure.map_apply (measurable_of_countable _) A.to_countable.measurableSet]
    congr 1; ext ω
    simp only [A, mem_preimage, mem_ofPred_eq, noLeft_embed, noBot_embed]
    rw [height_embed hm hn _ _ _ le_rfl le_rfl, height_embed hm hn _ _ _ le_rfl le_rfl]
  rw [e₁]
  have e₂ : model m' n' (labelRatio (-x)) (keepRatio (-x)) (1 / 2) A ≤
      mixedModel m' n' (-x) (-x + x / 4) A := by
    unfold mixedModel model
    refine thin (fun l => ∃ k, l = .inr (.inl k)) (s := Real.exp (-(x / 4)))
      ⟨(Real.exp_pos _).le, by rw [Real.exp_lt_one_iff]; linarith [hx.1]⟩ (fun l => ?_)
      (fun l hl => ?_) (fun l hl => ?_) A fun y y' h₁ h₂ => ?_
    · rcases l with l | l | l
      exacts [⟨hl.1.le, hl.2⟩, ⟨hk'.1.le, hk'.2⟩, by norm_num [ratio]]
    · obtain ⟨k, rfl⟩ := hl
      change keepRatio (-x) = keepRatio (-x + x / 4) * _
      rw [keepRatio, keepRatio, mul_assoc, ← Real.exp_add]; congr 2; ring
    · rcases l with l | l | l
      · rfl
      · exact absurd ⟨l, rfl⟩ hl
      · rfl
    · simp only [A, mem_ofPred_eq]
      have a : noLeft y = noLeft y' := by
        funext l
        rcases l with l | l | l
        · exact h₂ _ (by simp)
        · rfl
        · exact h₂ _ (by simp)
      have c := height_mono (x := noBot y) (y := noBot y') (fun l => by
        rcases l with l | l
        exacts [le_rfl, h₁ _]) (m' + 1) (n' + 1)
      rw [a]
      exact fun h => h.trans c
  refine e₂.trans (root_le ((left_first (x := -x) (r := x / 4) (by linarith [hx.1])
    (near _ le_rfl (by linarith [hx.1])) (near _ (by linarith [hx.1]) (by linarith [hx.1]))
    (near _ (by linarith [hx.1]) (by linarith [hx.1]))).trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 ?_))))
  have p := pot_second (m := -((m' : ℝ) + 1)) (n := -((n' : ℝ) + 1)) (x := -x + 2 * (x / 4))
    (r := x / 4) (k := ((m' : ℝ) + 1 + (n' + 1)) * x / 8) (by linarith [hx.1])
    (by linarith [hx.2]) (by linarith [hx.1]) fun y hy => by
      rw [curve_neg]
      have c := (curve_large (y := y) (by positivity) (by positivity) hx h).2
        (by linarith [hy.1]) (by linarith [hy.2])
      linarith
  rw [pot_neg, pot_neg, pot_neg, show -x + 2 * (x / 4) - x / 4 = -x + x / 4 by ring,
    show -x + 2 * (x / 4) - 2 * (x / 4) = -x by ring] at p
  have e : -(((m' : ℝ) + 1 + (n' + 1)) * x / 8 * (x / 4) ^ 2) =
    -(2 * (((m' : ℝ) + 1 + (n' + 1)) * x ^ 3 / 256)) := by ring
  linarith

end TetrominoDeposition.Goe.GeoTail
