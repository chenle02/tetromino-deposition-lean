/-
Le Chen. Exceptional fractions for all sufficiently large thresholds. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Excess

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)

variable {M : Measure Copies} {U : Readers} {B : ℝ → ℝ}
  {ρ d e n : ℝ}

lemma mem_indices (hd : 0 < d) (hde : d < e) (hn : 1 ≤ n) (j : ℕ) :
    j ∈ indices d e n ↔ n ^ d ≤ radius j ∧ radius j ≤ n ^ e := by
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hn' := zero_lt_one.trans_le hn
  have hy := div_nonneg (mul_nonneg (hd.trans hde).le (Real.log_nonneg hn)) h.le
  rw [indices,Finset.mem_Ico,Nat.ceil_le,Nat.lt_succ_iff,Nat.le_floor_iff hy,
    div_le_iff₀ h,le_div_iff₀ h,← Real.log_le_log_iff (Real.rpow_pos_of_pos hn' d)
      (radius_pos j),← Real.log_le_log_iff (radius_pos j) (Real.rpow_pos_of_pos hn' e)]
  simp only [radius, Real.log_pow, Real.log_rpow hn']

lemma indices_size (hd : 0 < d) (hde : d < e) (hn : 1 ≤ n) :
    ((e-d)/Real.log 2) * Real.log n - 1 ≤ ((indices d e n).card : ℝ) := by
  let x := d * Real.log n / Real.log 2
  let y := e * Real.log n / Real.log 2
  have h := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hx : 0 ≤ x := div_nonneg (mul_nonneg hd.le (Real.log_nonneg hn)) h.le
  have hxy : x ≤ y :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hde.le (Real.log_nonneg hn)) h.le
  have hc := Nat.ceil_lt_add_one hx
  have hf := Nat.lt_floor_add_one y
  have hl : (⌈x⌉₊ : ℝ) < ((⌊y⌋₊ + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have hs : ⌈x⌉₊ ≤ ⌊y⌋₊ + 1 := Nat.le_of_lt_succ (by exact_mod_cast hl)
  rw [indices, Nat.card_Ico, Nat.cast_sub hs, Nat.cast_add, Nat.cast_one,
    show (e-d)/Real.log 2 * Real.log n = y-x by unfold x y;ring]
  linarith

/-- Frequency and the individual guard estimate follow only from the
uniform tail and independence of the vectors. -/
lemma probability_bounds [IsProbabilityMeasure M] (hl : LocalTests B M U)
    (he : Exponential M U) (hρ : 0 < ρ) (hd : 0 < d) (hde : d < e) :
    Rare M U ρ ∧ Frequency M U ρ d e := by
  refine ⟨rare_of_exponential he hρ,?_⟩
  intro ε J hε hJ
  let a := (e-d)/Real.log 2
  have ha : 0 < a := div_pos (by linarith) (Real.log_pos (by norm_num))
  let A := (1+J/a)/ε
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨Z₀,h₀,hb⟩ := excess_bound hl he hρ hA.le
  refine ⟨Z₀,Real.exp (J/a),h₀,Real.exp_pos _,?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn Z hZ D hD
  refine ⟨excess_meas hl hD,(hb Z hZ D hD d e n ε).trans ?_⟩
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hn), ← Real.exp_add, Real.exp_le_exp,
    show 1 - A*ε = -(J/a) by unfold A; rw [div_mul_cancel₀ _ hε.ne'];ring]
  calc
    _ ≤ -(J/a)*(a*Real.log n - 1) := by
      exact mul_le_mul_of_nonpos_left (indices_size hd hde hn) (neg_nonpos.mpr (by positivity))
    _ = _ := by field_simp; ring

end TetrominoDeposition.Shells.Variables
