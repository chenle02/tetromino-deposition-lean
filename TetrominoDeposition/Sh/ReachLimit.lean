/-
Le Chen. P:sh-chord, U1: a multiplicative function of the age with a known first-order term is
an exponential. Book, Chapter 20.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

open Filter Topology
open scoped NNReal

namespace TetrominoDeposition.Sh.Reach

lemma exp_of_small {φ : ℝ≥0 → ℂ} {ψ : ℂ} {C : ℝ} (add : ∀ s t, φ (s+t) = φ s * φ t)
    (small : ∀ h : ℝ≥0, h ≤ 1 → ‖φ h - 1 - h * ψ‖ ≤ C * (h:ℝ)^2) (t : ℝ≥0) :
    φ t = Complex.exp (t * ψ) := by
  have zero : φ 0 = 1 := by
    have := small 0 zero_le_one
    simpa [sub_eq_zero] using this
  have pow (h : ℝ≥0) (m : ℕ) : φ (m * h) = φ h ^ m := by
    induction m with
    | zero => simpa using zero
    | succ m ih => rw [Nat.cast_succ,add_mul,one_mul,add,ih,pow_succ]
  let g : ℕ → ℂ := fun m => φ (t / m) - 1
  have lim : Tendsto (fun m : ℕ => (m:ℂ) * g m) atTop (𝓝 (t * ψ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have top : Tendsto (fun m : ℕ => C * (t:ℝ)^2 / (m:ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ top
    filter_upwards [eventually_ge_atTop (⌈t⌉₊ + 1)] with m hm
    have m0 : (0:ℝ) < m := by exact_mod_cast (Nat.succ_pos _).trans_le hm
    have tm : t ≤ m := (Nat.le_ceil t).trans (by exact_mod_cast (Nat.le_succ _).trans hm)
    have h1 : t / m ≤ 1 := div_le_one_of_le₀ tm zero_le
    have k := small (t/m) h1
    have e : (m:ℂ) * g m - t * ψ = m * (φ (t/m) - 1 - ((t/m : ℝ≥0) : ℂ) * ψ) := by
      have : (m:ℂ) ≠ 0 := by exact_mod_cast m0.ne'
      simp only [g]; push_cast; field_simp
    rw [e,norm_mul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left k m0.le).trans_eq ?_
    push_cast; field_simp
  have lim' := Complex.tendsto_one_add_pow_exp_of_tendsto lim
  refine tendsto_nhds_unique ?_ lim'
  refine (tendsto_const_nhds (x := φ t)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have : (m:ℝ≥0) ≠ 0 := by exact_mod_cast hm.ne'
  simp only [g,add_sub_cancel]
  rw [← pow,mul_div_cancel₀ _ this]

end TetrominoDeposition.Sh.Reach
