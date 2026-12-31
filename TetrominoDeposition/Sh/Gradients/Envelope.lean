/-
Le Chen. I12c. Enclose every admissible real size in a deterministic integer box. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Uniform

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

open Exchange.Weights (ell rare_power)

def radius (C n : ℝ) := ⌈n^(C+1)⌉₊

lemma large {C n : ℝ} (hC : 2 ≤ C) (hn : 1 ≤ n) : n ≤ (radius C n:ℝ) := by
  have he : n ≤ n^(C+1) := by
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)
  exact he.trans (Nat.le_ceil _)

lemma limit {C : ℝ} (hC : 2 ≤ C) : Tendsto (radius C) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (k:ℝ)] with n hn hk
  exact_mod_cast hk.trans (large hC hn)

lemma cover {C C₅ n H : ℝ} (hC : 2 ≤ C) (h₅ : 1 ≤ C₅) (hn : C₅ + 8 ≤ n)
    (hh : H ≤ n^C) : C₅*H+8 ≤ radius C n := by
  have hn' : 1 ≤ n := by linarith
  have ha := Real.one_le_rpow hn' (show 0 ≤ C by linarith)
  refine le_trans ?_ (Nat.le_ceil _)
  rw [Real.rpow_add (by linarith : 0 < n),Real.rpow_one]
  linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ C₅ by linarith),
    mul_le_mul_of_nonneg_right hn (show 0 ≤ n^C by linarith)]

lemma log_limit : Tendsto (fun n : ℝ => Real.log (2+n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)

lemma log_bound {C n : ℝ} (hC : 2 ≤ C) (hn : 2 ≤ n) :
    ell (radius C n) ≤ (C+2)*Real.log (2+n) := by
  have hn' : 1 ≤ n := by linarith
  have hp := Real.one_le_rpow hn' (show 0 ≤ C+1 by linarith)
  have hu : (radius C n:ℝ) < n^(C+1)+1 := Nat.ceil_lt_add_one (by linarith)
  rw [← Real.log_rpow (by linarith : 0 < 2+n)]
  unfold ell
  refine Real.log_le_log (by positivity) ?_
  rw [show C+2 = C+1+1 by ring,Real.rpow_add (by linarith : 0 < 2+n),Real.rpow_one]
  calc
    _ ≤ n^(C+1)*(2+n) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)) (by linarith)

lemma transfer {C B : ℝ} (hC : 2 ≤ C) (hB : 0 < B) (A : ℕ) :
    ∀ᶠ n : ℝ in atTop, B * ell (radius C n)^A ≤ Real.log (2+n)^((A+1:ℕ):ℝ) := by
  filter_upwards [eventually_ge_atTop 2,log_limit.eventually_ge_atTop (B*(C+2)^A)]
    with n hn hm
  have hl : 0 ≤ ell (radius C n) := Real.log_nonneg (by
    linarith [Nat.cast_nonneg (α := ℝ) (radius C n)])
  have ht : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  rw [Real.rpow_natCast,pow_succ]
  calc
    _ ≤ B * ((C+2)*Real.log (2+n))^A := by gcongr; exact log_bound hC hn
    _ = Real.log (2+n)^A * (B*(C+2)^A) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)

def errors (C : ℝ) (Q : ℕ) :=
  C * Real.exp (-ell Q ^ 2) + 30 * (Q:ℝ)^3 * Real.exp (-ell Q ^ 2)

lemma rare {C C₀ J : ℝ} (hC : 0 < C) (h₀ : 2 ≤ C₀) (hJ : 0 < J) :
    ∀ᶠ n : ℝ in atTop, errors C (radius C₀ n) ≤ (C+30)*n^(-J) := by
  filter_upwards [eventually_ge_atTop 1,(limit h₀).eventually (rare_power hJ.le)] with n hn he
  let Q := radius C₀ n
  have hQ : n ≤ (Q:ℝ) := large h₀ hn
  have h : (1:ℝ) ≤ Q := hn.trans hQ
  have h₁ : 1 ≤ (Q:ℝ)^6 := one_le_pow₀ h
  have h₂ : (Q:ℝ)^3 ≤ (Q:ℝ)^6 := pow_le_pow_right₀ h (by decide)
  have e : (Q:ℝ)^6 * Real.exp (-ell Q ^ 2) ≤ n^(-J) :=
    he.trans (Real.rpow_le_rpow_of_nonpos (by linarith) hQ (by linarith))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ C+30))
  unfold errors
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
