/-
Le Chen. Errors below every power of a small parameter t, uniformly over a set D of parameters
(the class written with a calligraphic E in the book), and the change of an expectation on an
event of small probability. Book, Chapter 18.
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped ENNReal

namespace TetrominoDeposition.Goe.Jump

variable {α E : Type*} [SeminormedAddCommGroup E] {D : Set α} {t : α → ℝ}

/-- e is at most C_N t^N on D, for every N. -/
def Negl (D : Set α) (t : α → ℝ) (e : α → E) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ D, ‖e a‖ ≤ C * t a ^ N

/-- e is at most a power of 1/t on D. -/
def Poly (D : Set α) (t : α → ℝ) (e : α → E) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 ≤ C ∧ ∀ a ∈ D, ‖e a‖ ≤ C * (t a)⁻¹ ^ n

/-- The range of the parameter. -/
def Unit01 (D : Set α) (t : α → ℝ) : Prop := ∀ a ∈ D, 0 < t a ∧ t a ≤ 1

lemma Negl.of_le {F : Type*} [SeminormedAddCommGroup F] {e : α → E} {f : α → F}
    (hf : Negl D t f) (h : ∀ a ∈ D, ‖e a‖ ≤ ‖f a‖) : Negl D t e := fun N => by
  obtain ⟨C, h0, hC⟩ := hf N
  exact ⟨C, h0, fun a ha => (h a ha).trans (hC a ha)⟩

lemma Poly.of_le {F : Type*} [SeminormedAddCommGroup F] {e : α → E} {f : α → F}
    (hf : Poly D t f) (h : ∀ a ∈ D, ‖e a‖ ≤ ‖f a‖) : Poly D t e := by
  obtain ⟨C, n, h0, hC⟩ := hf
  exact ⟨C, n, h0, fun a ha => (h a ha).trans (hC a ha)⟩

lemma Negl.congr {e f : α → E} (hf : Negl D t f) (h : ∀ a ∈ D, e a = f a) : Negl D t e :=
  hf.of_le fun a ha => by rw [h a ha]

lemma Negl.mono {D' : Set α} {e : α → E} (hf : Negl D t e) (h : D' ⊆ D) : Negl D' t e := fun N => by
  obtain ⟨C, h0, hC⟩ := hf N
  exact ⟨C, h0, fun a ha => hC a (h ha)⟩

lemma Negl.comp {β : Type*} {D' : Set β} {e : α → E} (hf : Negl D t e) (φ : β → α)
    (h : ∀ b ∈ D', φ b ∈ D) : Negl D' (t ∘ φ) (e ∘ φ) := fun N => by
  obtain ⟨C, h0, hC⟩ := hf N
  exact ⟨C, h0, fun b hb => hC _ (h b hb)⟩

lemma Negl.add {e f : α → E} (he : Negl D t e) (hf : Negl D t f) :
    Negl D t fun a => e a + f a := fun N => by
  obtain ⟨C, h0, hC⟩ := he N
  obtain ⟨C', h0', hC'⟩ := hf N
  exact ⟨C + C', add_nonneg h0 h0', fun a ha => (norm_add_le _ _).trans (by
    linarith [hC a ha, hC' a ha, add_mul C C' (t a ^ N)])⟩

lemma Negl.neg {e : α → E} (he : Negl D t e) : Negl D t fun a => -e a :=
  he.of_le fun a _ => by rw [norm_neg]

lemma Negl.sub {e f : α → E} (he : Negl D t e) (hf : Negl D t f) :
    Negl D t fun a => e a - f a := by
  simpa only [sub_eq_add_neg] using he.add hf.neg

lemma Negl.norm {e : α → E} (he : Negl D t e) : Negl D t fun a => ‖e a‖ :=
  he.of_le fun a _ => by rw [norm_norm]

lemma negl_zero : Negl D t fun _ => (0 : E) := fun _ => ⟨0, le_rfl, fun a _ => by simp⟩

/-- A bound by a negligible number, with no reference to the norm of the bound. -/
lemma Negl.of_bound {e : α → E} {r : α → ℝ} (hr : Negl D t r) (h : ∀ a ∈ D, ‖e a‖ ≤ r a) :
    Negl D t e := hr.of_le fun a ha => (h a ha).trans (Real.le_norm_self _)

lemma Poly.of_bound {e : α → E} {r : α → ℝ} (hr : Poly D t r) (h : ∀ a ∈ D, ‖e a‖ ≤ r a) :
    Poly D t e := hr.of_le fun a ha => (h a ha).trans (Real.le_norm_self _)

lemma poly_const (c : E) : Poly D t fun _ => c := ⟨‖c‖, 0, norm_nonneg _, fun a _ => by simp⟩

lemma poly_inv (ht : Unit01 D t) (n : ℕ) : Poly D t fun a => (t a)⁻¹ ^ n :=
  ⟨1, n, zero_le_one, fun a ha => by
    rw [one_mul, Real.norm_of_nonneg (by have := (ht a ha).1; positivity)]⟩

lemma one_le_inv {a : α} (ht : Unit01 D t) (ha : a ∈ D) : 1 ≤ (t a)⁻¹ :=
  (one_le_inv₀ (ht a ha).1).2 (ht a ha).2

lemma Poly.add (ht : Unit01 D t) {e f : α → E} (he : Poly D t e) (hf : Poly D t f) :
    Poly D t fun a => e a + f a := by
  obtain ⟨C, n, h0, hC⟩ := he
  obtain ⟨C', n', h0', hC'⟩ := hf
  refine ⟨C + C', max n n', add_nonneg h0 h0', fun a ha => (norm_add_le _ _).trans ?_⟩
  have h1 := one_le_inv ht ha
  have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_left n n')) h0
  have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (le_max_right n n')) h0'
  linarith [hC a ha, hC' a ha, add_mul C C' ((t a)⁻¹ ^ max n n')]

lemma Poly.neg {e : α → E} (he : Poly D t e) : Poly D t fun a => -e a :=
  he.of_le fun a _ => by rw [norm_neg]

lemma Poly.sub (ht : Unit01 D t) {e f : α → E} (he : Poly D t e) (hf : Poly D t f) :
    Poly D t fun a => e a - f a := by
  simpa only [sub_eq_add_neg] using he.add ht hf.neg

lemma Negl.poly {e : α → E} (he : Negl D t e) : Poly D t e := by
  obtain ⟨C, h0, hC⟩ := he 0
  exact ⟨C, 0, h0, by simpa using hC⟩

section Ring

variable {A : Type*} [SeminormedRing A]

lemma Poly.mul (ht : Unit01 D t) {e f : α → A} (he : Poly D t e) (hf : Poly D t f) :
    Poly D t fun a => e a * f a := by
  obtain ⟨C, n, h0, hC⟩ := he
  obtain ⟨C', n', h0', hC'⟩ := hf
  refine ⟨C * C', n + n', mul_nonneg h0 h0', fun a ha => (norm_mul_le _ _).trans ?_⟩
  have := (ht a ha).1
  calc ‖e a‖ * ‖f a‖ ≤ (C * (t a)⁻¹ ^ n) * (C' * (t a)⁻¹ ^ n') :=
        mul_le_mul (hC a ha) (hC' a ha) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma Poly.pow (ht : Unit01 D t) {e : α → A} (he : Poly D t e) (n : ℕ) :
    Poly D t fun a => e a ^ n := by
  induction n with
  | zero => simpa using poly_const (1 : A)
  | succ n ih => simpa only [pow_succ] using ih.mul ht he

lemma Negl.poly_mul (ht : Unit01 D t) {e f : α → A} (he : Poly D t e) (hf : Negl D t f) :
    Negl D t fun a => e a * f a := fun N => by
  obtain ⟨C, n, h0, hC⟩ := he
  obtain ⟨C', h0', hC'⟩ := hf (N + n)
  refine ⟨C * C', mul_nonneg h0 h0', fun a ha => (norm_mul_le _ _).trans ?_⟩
  have := (ht a ha).1
  calc ‖e a‖ * ‖f a‖ ≤ (C * (t a)⁻¹ ^ n) * (C' * t a ^ (N + n)) :=
        mul_le_mul (hC a ha) (hC' a ha) (norm_nonneg _) (by positivity)
    _ = C * C' * t a ^ N * ((t a)⁻¹ * t a) ^ n := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [inv_mul_cancel₀ this.ne', one_pow, mul_one]

lemma Negl.mul_poly (ht : Unit01 D t) {e f : α → A} (he : Negl D t e) (hf : Poly D t f) :
    Negl D t fun a => e a * f a := fun N => by
  obtain ⟨C, n, h0, hC⟩ := hf
  obtain ⟨C', h0', hC'⟩ := he (N + n)
  refine ⟨C' * C, mul_nonneg h0' h0, fun a ha => (norm_mul_le _ _).trans ?_⟩
  have := (ht a ha).1
  calc ‖e a‖ * ‖f a‖ ≤ (C' * t a ^ (N + n)) * (C * (t a)⁻¹ ^ n) :=
        mul_le_mul (hC' a ha) (hC a ha) (norm_nonneg _) (by positivity)
    _ = C' * C * t a ^ N * ((t a)⁻¹ * t a) ^ n := by rw [pow_add, mul_pow]; ring
    _ = _ := by rw [inv_mul_cancel₀ this.ne', one_pow, mul_one]

end Ring

lemma Negl.sqrt (ht : Unit01 D t) {e : α → ℝ} (he : Negl D t e) :
    Negl D t fun a => √(e a) := fun N => by
  obtain ⟨C, h0, hC⟩ := he (2 * N)
  refine ⟨√C, Real.sqrt_nonneg _, fun a ha => ?_⟩
  have := (ht a ha).1
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc √(e a) ≤ √(C * (t a ^ N) ^ 2) := Real.sqrt_le_sqrt
        ((Real.le_norm_self _).trans ((hC a ha).trans_eq (by rw [← pow_mul, mul_comm N 2])))
    _ = _ := by rw [Real.sqrt_mul h0, Real.sqrt_sq (by positivity)]

/-- The exponential of a power of 1/t. -/
lemma negl_exp (ht : Unit01 D t) {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {m : ℕ} (hm : 0 < m) :
    Negl D t fun a => Real.exp (-(c * (κ * (t a)⁻¹ ^ m) ^ c)) := fun N => by
  obtain ⟨n, hn⟩ := exists_nat_gt ((N : ℝ) / (m * c))
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨n.factorial / (c ^ n * κ ^ (c * n)), by positivity, fun a ha => ?_⟩
  obtain ⟨h1, h2⟩ := ht a ha
  set s := t a
  set x := c * (κ * s⁻¹ ^ m) ^ c with hx
  have x0 : 0 < x := by positivity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg]
  have e := Real.pow_div_factorial_le_exp x x0.le n
  have f0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have xn : x ^ n = c ^ n * κ ^ (c * n) * s⁻¹ ^ (m * (c * n) : ℝ) := by
    rw [hx, mul_pow, ← Real.rpow_natCast ((κ * s⁻¹ ^ m) ^ c), ← Real.rpow_mul (by positivity),
      Real.mul_rpow hκ.le (by positivity), ← Real.rpow_natCast s⁻¹ m,
      ← Real.rpow_mul (by positivity), mul_assoc]
  have p : s⁻¹ ^ (N : ℝ) ≤ s⁻¹ ^ (m * (c * n) : ℝ) := by
    refine Real.rpow_le_rpow_of_exponent_le ((one_le_inv₀ h1).2 h2) ?_
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  rw [Real.rpow_natCast] at p
  calc (Real.exp x)⁻¹ ≤ (x ^ n / n.factorial)⁻¹ := inv_anti₀ (by positivity) e
    _ = n.factorial / (c ^ n * κ ^ (c * n) * s⁻¹ ^ (m * (c * n) : ℝ)) := by rw [inv_div, xn]
    _ ≤ n.factorial / (c ^ n * κ ^ (c * n) * s⁻¹ ^ N) := by gcongr
    _ = _ := by rw [inv_pow]; field_simp

/-! ### Events of small probability -/

/-- Two integrands that agree off an event of probability at most ε and have L² norm at most A have
integrals that differ by at most 2 A √ε. -/
theorem integral_change {Ω F : Type*} [MeasurableSpace Ω] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → F} {N : Set Ω} {A ε : ℝ} (hA : 0 ≤ A)
    (hε : 0 ≤ ε)
    (nf : eLpNorm f 2 P ≤ ENNReal.ofReal A) (ng : eLpNorm g 2 P ≤ ENNReal.ofReal A)
    (hN : P N ≤ ENNReal.ofReal ε) (h : ∀ p ∉ N, f p = g p) :
    ‖∫ p, f p ∂P - ∫ p, g p ∂P‖ ≤ 2 * A * √ε := by
  have lf : MemLp f 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (nf.trans_lt ENNReal.ofReal_lt_top)
  have lg : MemLp g 2 P :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (ng.trans_lt ENNReal.ofReal_lt_top)
  set M := toMeasurable P N
  have mM : MeasurableSet M := measurableSet_toMeasurable _ _
  have l : MemLp (fun p => f p - g p) 2 P := lf.sub lg
  have e : (fun p => f p - g p) = M.indicator fun p => f p - g p := by
    ext p
    by_cases hp : p ∈ M
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp, h p fun q => hp (subset_toMeasurable _ _ q), sub_self]
  rw [← integral_sub (lf.integrable one_le_two) (lg.integrable one_le_two), e,
    integral_indicator mM]
  have b1 : ‖∫ p in M, f p - g p ∂P‖ₑ ≤ eLpNorm (fun p => f p - g p) 1 (P.restrict M) := by
    rw [eLpNorm_one_eq_lintegral_eNorm l.aestronglyMeasurable.restrict]
    exact eNorm_integral_le_lintegral_eNorm _
  have b2 : eLpNorm (fun p => f p - g p) 1 (P.restrict M) ≤
      eLpNorm (fun p => f p - g p) 2 (P.restrict M) * (P.restrict M) univ ^ (1 / 2 : ℝ) := by
    have := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
      (l.aestronglyMeasurable.restrict (s := M))
    norm_num at this ⊢
    exact this
  have b3 : eLpNorm (fun p => f p - g p) 2 (P.restrict M) ≤ ENNReal.ofReal (2 * A) := by
    refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((eLpNorm_sub_le one_le_two).trans ((add_le_add nf ng).trans_eq ?_))
    rw [← ENNReal.ofReal_add hA hA, two_mul]
  have b4 : (P.restrict M) univ ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal √ε := by
    rw [Measure.restrict_apply_univ, measure_toMeasurable, Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_rpow_of_nonneg hε (by norm_num)]
    exact ENNReal.rpow_le_rpow hN (by norm_num)
  have := (b1.trans b2).trans (mul_le_mul' b3 b4)
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm] at this
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 this

end TetrominoDeposition.Goe.Jump
