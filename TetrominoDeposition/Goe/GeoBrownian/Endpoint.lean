/- Le Chen. Uniform endpoint correction for the reverse minimum, over the whole reachable region
from labels in [-n,n]. -/
module

public import TetrominoDeposition.Goe.GeoLayer.Closure
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace TetrominoDeposition.Goe.Geo.Reverse

variable {T : Type} [MeasurableSpace T] {μ : Measure T} [IsProbabilityMeasure μ]
  {w : T → Weights}

private lemma point (hw : FairWeights μ w) (x : ℤ × ℤ) (u : ℝ) :
    μ.real {ω | u ≤ (w ω x : ℝ)} ≤ Real.exp (-Real.log (3/2) * u) * 2 := by
  have h : HasLaw (fun ω => (w ω x : ℝ)) (geoLaw (1/2)) μ := HasLaw.comp
    (Y := fun j : ℕ => (j : ℝ)) ⟨(measurable_of_countable _).aemeasurable, geoLaw_half⟩ (hw.law x)
  have m := geoLaw_exp (s := 1/2) (t := Real.log (3/2)) (by norm_num) (by norm_num)
    (by rw [Real.exp_log (by norm_num)]; norm_num)
  have e : mgf (fun ω => (w ω x : ℝ)) μ (Real.log (3/2)) = 2 := by
    exact (h.integral_comp m.1.aestronglyMeasurable).trans
      (m.2.trans (by rw [Real.exp_log (by norm_num)]; norm_num))
  exact (measure_ge_le_exp_mul_mgf (X := fun ω => (w ω x : ℝ)) (μ := μ)
    (t := Real.log (3/2)) u (Real.log_nonneg (by norm_num)) (h.integrable_comp m.1)).trans
    (mul_le_mul_of_nonneg_left e.le (Real.exp_pos _).le)

def huge (w : Weights) (n : ℕ) (l : ℤ) (u : ℝ) : Prop :=
  ∃ i ∈ Finset.Icc (-(2*n) : ℤ) (2*n), u ≤ (w (i,l) : ℝ)

private lemma one_level (hw : FairWeights μ w) (n : ℕ) (hn : 1 ≤ n) (l : ℤ) (u : ℝ) :
    μ.real {ω | huge (w ω) n l u} ≤
      10 * n * Real.exp (-Real.log (3/2) * u) := by
  let A := Finset.Icc (-(2*n) : ℤ) (2*n)
  let E := fun i : ℤ => {ω | u ≤ (w ω (i,l) : ℝ)}
  have hs : {ω | huge (w ω) n l u} ⊆ ⋃ i ∈ A, E i := by
    rintro ω ⟨i,hi,he⟩
    exact mem_iUnion₂.mpr ⟨i,hi,he⟩
  refine (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le A E).trans ?_)
  refine (Finset.sum_le_sum (fun i _ => point hw (i,l) u)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc : (A.card : ℝ) ≤ 5*n := by
    have : A.card ≤ 5*n := by unfold A; rw [Int.card_Icc]; omega
    exact_mod_cast this
  nlinarith only [mul_le_mul_of_nonneg_right hc (Real.exp_pos (-Real.log (3/2)*u)).le]

lemma endpoints (hw : FairWeights μ w) (L : ℕ → ℕ) (hL : ∀ᶠ n in atTop, L n ≤ n)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ {ω | ∃ i j : ℤ, -(n : ℤ) ≤ i ∧ i ≤ n ∧ i ≤ j ∧ j ≤ i + L n ∧
      ε * (sigma * (n : ℝ) ^ (1/3 : ℝ)) < |(w ω (i,0) : ℝ) - w ω (j,L n)|}) atTop (𝓝 0) := by
  let c := Real.log (3/2) * (ε * sigma)
  have hc : 0 < c := mul_pos (Real.log_pos (by norm_num)) (by unfold sigma; positivity)
  have ht : Tendsto (fun n : ℕ => 20 * n * Real.exp (-c * (n : ℝ) ^ (1/3 : ℝ))) atTop
      (𝓝 (0 : ℝ)) := by
    have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 c hc).comp
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop)
    have hh := he.const_mul 20
    simpa only [Function.comp_def, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
      inv_mul_cancel₀ (by norm_num : (3:ℝ) ≠ 0), Real.rpow_one, mul_zero, mul_assoc] using hh
  have hzero := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hzero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hL, eventually_ge_atTop 1] with n hn h1
  let u := ε * (sigma * (n : ℝ) ^ (1/3 : ℝ))
  have hs : {ω | ∃ i j : ℤ, -(n : ℤ) ≤ i ∧ i ≤ n ∧ i ≤ j ∧ j ≤ i + L n ∧
      u < |(w ω (i,0) : ℝ) - w ω (j,L n)|} ⊆
      {ω | huge (w ω) n 0 u} ∪ {ω | huge (w ω) n (L n) u} := by
    rintro ω ⟨i,j,h₁,h₂,h₃,h₄,h⟩
    rcases lt_abs.mp h with h|h
    · exact Or.inl ⟨i, Finset.mem_Icc.mpr (by constructor <;> omega),
        by linarith [Nat.cast_nonneg (α := ℝ) (w ω (j,L n))]⟩
    · exact Or.inr ⟨j, Finset.mem_Icc.mpr (by constructor <;> omega),
        by linarith [Nat.cast_nonneg (α := ℝ) (w ω (i,0))]⟩
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono hs (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add (one_level hw n h1 0 u)
      (one_level hw n h1 (L n) u)).trans ?_)))
  have he : -Real.log (3/2)*u = -c * (n : ℝ) ^ (1/3 : ℝ) := by unfold u c; ring
  rw [he]
  exact le_of_eq (by ring)

end TetrominoDeposition.Goe.Geo.Reverse
