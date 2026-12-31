/-
Le Chen. A uniform bound on failure in a distant shell. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Allowance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)

variable {M : Measure Copies} [IsProbabilityMeasure M] {U : Readers}

lemma failure_tail {C c : ℝ}
    (h : ∀ D, 1 ≤ D → ∀ I y, 1 ≤ y →
      M.real {z | ∃ j, y < value U D I j z} ≤ C * Real.exp (-c*y))
    {ρ Z D : ℝ} (hD : 1 ≤ D) (I : Band) (j : ℕ) (ha : 1 ≤ allowance ρ Z I j) :
    M.real (test U ρ Z D I j)ᶜ ≤ C * Real.exp (-c * allowance ρ Z I j) := by
  refine (measureReal_mono ?_).trans (h D hD I _ ha)
  intro z hz
  exact ⟨j,not_le.mp hz⟩

lemma rare_of_exponential (h : Exponential M U) {ρ : ℝ} (hρ : 0 < ρ) :
    Rare M U ρ := by
  obtain ⟨C,c,hC,hc,ht⟩ := h
  intro ε hε
  let b := Real.log 2 * ρ
  have hb : 0 < b := mul_pos (Real.log_pos (by norm_num)) hρ
  have hlim : Tendsto (fun k : ℕ => Real.exp ((k:ℝ)*b)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hb)
  filter_upwards [hlim.eventually (eventually_ge_atTop 1),
    hlim.eventually (eventually_ge_atTop (Real.log (C/ε)/c))] with k hk hk' D hD Z hZ I
  let y := Real.exp ((k:ℝ)*b)
  apply le_trans _ (show C * Real.exp (-c*y) ≤ ε from by
    have hle : Real.log (C/ε) ≤ c*y := by
      rw [mul_comm]
      exact (div_le_iff₀ hc).mp hk'
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
      mul_comm, ← div_le_iff₀ hε, ← Real.log_le_iff_le_exp (div_pos hC hε)]
    exact hle)
  refine (measureReal_mono ?_).trans (ht D hD I y hk)
  rintro z ⟨j,hj,hbad⟩
  have hkj : k + level I ≤ j := by
    apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
    rw [pow_add]
    exact hj
  have hg : (k:ℝ) ≤ gap (level I) j := by
    exact_mod_cast (show k ≤ gap (level I) j by unfold gap; omega)
  refine ⟨j, lt_of_le_of_lt ?_ (not_le.mp hbad)⟩
  rw [allowance_eq]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hg hb.le)).trans
    (le_mul_of_one_le_left (Real.exp_pos _).le hZ)

end TetrominoDeposition.Shells.Variables
