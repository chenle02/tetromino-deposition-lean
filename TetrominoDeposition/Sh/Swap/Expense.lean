/- Le Chen. J1–J3. From normalized probability to unnormalized mass, with both volume factors. -/
module

public import TetrominoDeposition.Sh.Swap.Bulk

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

namespace Trial

variable {t : Trial} {τ : Measure Cut} {K : ℝ}

lemma expense {n L : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L) (hu : L ≤ 3*n)
    (hk : 0 < K) :
    3 * n^(11/2:ℝ) * (3 * n^(11/2:ℝ)) * ((4*L^2+2)^2 * (K * n^(-19:ℝ))) ≤
      12996 * K * n^(-4:ℝ) := by
  have hp : 0 < n := by linarith
  have h : 4*L^2+2 ≤ 38*n^2 := by nlinarith
  calc
    _ ≤ 3 * n^(11/2:ℝ) * (3 * n^(11/2:ℝ)) * ((38*n^2)^2 * (K * n^(-19:ℝ))) := by
      gcongr
    _ = 12996 * K * n^(11/2:ℝ) * n^(11/2:ℝ) * n^(4:ℕ) * n^(-19:ℝ) := by ring
    _ = _ := by
      rw [← Real.rpow_natCast, mul_assoc (12996*K),← Real.rpow_add hp,
        mul_assoc (12996*K),← Real.rpow_add hp,mul_assoc (12996*K),← Real.rpow_add hp]
      norm_num

lemma cost [IsProbabilityMeasure τ] (hM : t.M.Law) (ha : t.Allowed)
    (hn : 1 ≤ (t.n:ℝ)) (hL : 1 ≤ t.L) (hu : t.L ≤ 3*t.n)
    (he : t.volume = t.scale • τ) (hs : t.scale ≤ ENNReal.ofReal (3*(t.n:ℝ)^(11/2:ℝ)))
    (hi : ∀ᵐ x ∂Ordered.jointLaw τ t.M.μ, t.InteriorCuts x)
    (hk : 0 < K) {E : Set Pairs}
    (hE : (Ordered.jointLaw τ t.M.μ).real E ≤ K * (t.n:ℝ)^(-19:ℝ)) :
    t.mass E ≤ ENNReal.ofReal (12996*K * (t.n:ℝ)^(-4:ℝ)) := by
  have hm := hM.1
  have ht : Ordered.jointLaw τ t.M.μ E ≤ ENNReal.ofReal (K * (t.n:ℝ)^(-19:ℝ)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (Ordered.jointLaw τ t.M.μ) E)]
    exact ENNReal.ofReal_le_ofReal hE
  apply (mass_le hM ha hL he hi E).trans
  refine (mul_le_mul' (mul_le_mul' hs hs) (mul_le_mul' le_rfl ht)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (expense hn hL hu hk)

lemma cap_range {b₀ : ℝ} (hb : 0 < b₀) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ cap b₀ n ∧ cap b₀ n ≤ 3*n := by
  have ht : Tendsto (fun n : ℕ => (2 : ℝ) + n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have h := ((isLittleO_log_rpow_rpow_atTop b₀ (show (0:ℝ) < 1 by norm_num)).comp_tendsto
    ht).bound one_pos
  filter_upwards [h,log_large.eventually_ge_atTop 1,eventually_ge_atTop 1] with n hn hl h1
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  simp only [Function.comp,one_mul,Real.rpow_one,Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ 2+n)] at hn
  exact ⟨Real.one_le_rpow hl hb.le,(le_abs_self _).trans (hn.trans (by linarith))⟩

end Trial

end TetrominoDeposition.Sh.Swap
