/- Le Chen. T:width-limit. Mean squared errors of finite samples. Book, Chapter 6. -/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {ι : Type} [Fintype ι]

def sample (X : ι → ℝ) : ℝ := (∑ i, X i) / (Fintype.card ι : ℝ)

lemma sample_bound [Nonempty ι] (X : ι → ℝ) (a : ℝ) (h : ∀ i, X i ≤ a) :
    sample X ≤ a := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hc).mpr
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm a] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)

lemma sample_sq [Nonempty ι] (X : ι → ℝ) (c : ℝ) :
    (sample X - c)^2 ≤ sample (fun i => (X i - c)^2) := by
  have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have hj := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => X i - c)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_sub_distrib] at hj
  unfold sample
  rw [div_sub' hc.ne', div_pow, div_le_div_iff₀ (by positivity) hc]
  exact (mul_le_mul_of_nonneg_right hj hc.le).trans_eq (by ring)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma sample_mem (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 P) :
    MemLp (fun ω => sample (fun i => X i ω)) 2 P := by
  have hm : MemLp (fun ω => ∑ i, X i ω) 2 P :=
    memLp_finsetSum _ fun i _ => hX i
  simpa only [sample,div_eq_mul_inv] using hm.mul_const (Fintype.card ι : ℝ)⁻¹

lemma mse_nonneg (P : Measure Ω) (X : Ω → ℝ) (c : ℝ) : 0 ≤ mse P X c :=
  integral_nonneg fun _ => sq_nonneg _

variable [IsProbabilityMeasure P]

lemma mse_sample [Nonempty ι] (X : ι → Ω → ℝ) (hX : ∀ i, MemLp (X i) 2 P) (c : ℝ) :
    mse P (fun ω => sample (fun i => X i ω)) c ≤ sample (fun i => mse P (X i) c) := by
  have he (i : ι) : Integrable (fun ω => (X i ω - c)^2) P :=
    ((hX i).sub (memLp_const c)).integrable_sq
  have hi : Integrable (fun ω => sample (fun i => (X i ω - c)^2)) P :=
    (integrable_finsetSum _ (fun i _ => he i)).div_const _
  refine (integral_mono ((sample_mem X hX).sub (memLp_const c)).integrable_sq hi
    (fun ω => sample_sq (fun i => X i ω) c)).trans_eq ?_
  simp only [sample, mse, integral_div, integral_finsetSum _ (fun i _ => he i)]

lemma mse_pair {X Y : Ω → ℝ} (hx : MemLp X 2 P) (hy : MemLp Y 2 P) (c : ℝ) :
    mse P X c ≤ 2 * (mse P (fun ω => X ω - Y ω) 0 + mse P Y c) := by
  unfold mse
  simp only [sub_zero]
  have i₁ : Integrable (fun ω => (X ω - Y ω)^2) P := (hx.sub hy).integrable_sq
  have i₂ : Integrable (fun ω => (Y ω - c)^2) P := (hy.sub (memLp_const c)).integrable_sq
  rw [← integral_add i₁ i₂, ← integral_const_mul]
  refine integral_mono (hx.sub (memLp_const c)).integrable_sq
    ((i₁.add i₂).const_mul 2) (fun ω => ?_)
  nlinarith only [sq_nonneg (X ω - 2 * Y ω + c)]

end TetrominoDeposition.FiniteRing.Limit
