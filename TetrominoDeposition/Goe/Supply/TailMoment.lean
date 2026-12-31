/-
Le Chen. T:goe-flat: second moments from a tail, and the second moment of the full
and the restricted current of one step, for any rate, any Lipschitz drift and any closed
window. Book, Chapter 18. The bound on one step is a hypothesis here (`StepTail`).
-/
module

public import TetrominoDeposition.Goe.Supply.SiteMean

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function
open scoped NNReal ENNReal

namespace TetrominoDeposition.Goe.Supply

/-- The sum of the layers. -/
def layers (D : ℝ) (n : ℕ) : ℝ :=
  1 + ∑' m : ℕ, ((m : ℝ) + 2) ^ (2 * n) * (D * Real.exp (-((m : ℝ) + 1)))

/-- The constant of the second moment. -/
def momentConst (D : ℝ) (n : ℕ) : ℝ := D * √(layers D n)

lemma layers_summable (D : ℝ) (n : ℕ) :
    Summable fun m : ℕ => ((m : ℝ) + 2) ^ (2 * n) * (D * Real.exp (-((m : ℝ) + 1))) := by
  have h := (summable_nat_add_iff 2).2 (Real.summable_pow_mul_exp_neg_nat_mul (2 * n) one_pos)
  refine (h.mul_left (D * Real.exp 1)).congr fun m => ?_
  have e : Real.exp (-((m : ℝ) + 1)) = Real.exp 1 * Real.exp (-1 * ((m + 2 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  rw [e]; push_cast; ring

lemma layers_one {D : ℝ} (hD : 0 < D) (n : ℕ) : 1 ≤ layers D n :=
  le_add_of_nonneg_right (tsum_nonneg fun m => by positivity)

lemma momentConst_pos {D : ℝ} (hD : 0 < D) (n : ℕ) : 0 < momentConst D n :=
  mul_pos hD (Real.sqrt_pos.2 (by linarith [layers_one hD n]))

/-- **A second moment from a tail.** -/
theorem moment_of_tail {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX : AEStronglyMeasurable X μ) {D b : ℝ} {n : ℕ} (hD : 0 < D) (hb : 0 < b)
    (h : ∀ u : ℝ, 1 ≤ u → μ {x | ¬ |X x| ≤ D * b * u ^ n} ≤ ENNReal.ofReal (D * Real.exp (-u))) :
    eLpNorm X 2 μ ≤ ENNReal.ofReal (momentConst D n * b) := by
  classical
  have q : 0 < D * b := mul_pos hD hb
  let E (m : ℕ) : Set α := {x | ¬ |X x| ≤ D * b * ((m : ℝ) + 1) ^ n}
  let T (m : ℕ) : Set α := toMeasurable μ (E m)
  let w (m : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((m : ℝ) + 2) ^ (2 * n))
  have hT (m : ℕ) : MeasurableSet (T m) := measurableSet_toMeasurable _ _
  have one_w (m : ℕ) : 1 ≤ w m := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith [m.cast_nonneg (α := ℝ)]))
  have point (x : α) : ‖X x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((D * b) ^ 2) * (1 + ∑' m, (T m).indicator (fun _ => w m) x) := by
    have en : ‖X x‖ₑ ^ 2 = ENNReal.ofReal (|X x| ^ 2) := by
      rw [ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ofReal_norm]
    by_cases ex : ∃ m : ℕ, |X x| ≤ D * b * ((m : ℝ) + 1) ^ n
    · have hs := Nat.find_spec ex
      rcases hm : Nat.find ex with _ | m
      · rw [hm] at hs
        rw [en]
        refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)).trans
          (le_mul_of_one_le_right zero_le (le_add_right le_rfl))
        simpa using hs
      · rw [hm] at hs
        have ht : x ∈ T m := subset_toMeasurable _ _ (Nat.find_min ex (by omega))
        have le1 : w m ≤ ∑' m, (T m).indicator (fun _ => w m) x := by
          refine le_trans (le_of_eq ?_) (le_tsum _ m)
          rw [indicator_of_mem ht]
        rw [en]
        refine le_trans ?_ (mul_le_mul_right (le1.trans (le_add_left le_rfl)) _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans (le_of_eq ?_)
        push_cast; ring
    · have all (m : ℕ) : x ∈ T m := subset_toMeasurable _ _ fun c => ex ⟨m, c⟩
      have top : ∑' m, (T m).indicator (fun _ => w m) x = ⊤ := by
        refine top_unique ?_
        rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero (α := ℝ≥0∞))]
        refine tsum_le_tsum fun m => ?_
        rw [indicator_of_mem (all m)]
        exact one_w m
      rw [top, add_top, ENNReal.mul_top (by simpa using q.ne')]
      exact le_top
  have total : ∫⁻ x, ‖X x‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal ((D * b) ^ 2 * layers D n) := by
    refine (lintegral_mono point).trans ?_
    have mt : Measurable fun x => ∑' m, (T m).indicator (fun _ => w m) x :=
      Measurable.tsum fun m => measurable_const.indicator (hT m)
    have ms : Measurable fun x => 1 + ∑' m, (T m).indicator (fun _ => w m) x :=
      measurable_const.add mt
    rw [lintegral_const_mul _ ms, lintegral_add_left measurable_const, lintegral_tsum fun m => (measurable_const.indicator (hT m)).aemeasurable,
      ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    rw [layers, ENNReal.ofReal_add zero_le_one (tsum_nonneg fun m => by positivity),
      ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (layers_summable D n)]
    refine add_le_add (by simp) (tsum_le_tsum fun m => ?_)
    rw [lintegral_indicator_const (hT m), measure_toMeasurable, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right (h _ (by linarith [m.cast_nonneg (α := ℝ)])) _
  have l0 : 0 ≤ layers D n := by linarith [layers_one hD n]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hX]
  have e2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [e2]
  have e3 : ∫⁻ x, ‖X x‖ₑ ^ (2 : ℝ) ∂μ = ∫⁻ x, ‖X x‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr fun x => ?_
    exact_mod_cast ENNReal.rpow_natCast ‖X x‖ₑ 2
  rw [e3]
  refine (ENNReal.rpow_le_rpow total (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul (by positivity), Real.sqrt_sq q.le, momentConst]
  congr 1; ring

/-- **The second moment of one step.** For drifts g with Lipschitz constant A and A h^(1/3) ≤ M,
the current at x computed on any closed window that contains x has L² norm at most C h^(1/3). -/
theorem step_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {k : ℝ → Ω → ℝ → ℝ → ℝ} {V : ℝ≥0} (meas : ∀ h : ℝ, 0 < h → Measurable (k h))
    (cont : ∀ h : ℝ, 0 < h → ∀ ω, Continuous (uncurry (k h ω))) (t : StepTail P k V) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Type) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
      (B : S → ℝ → ℝ), LineBrownian Q V B → ∀ (A : ℝ≥0) (g : ℝ → ℝ), LipschitzWith A g →
      ∀ h x : ℝ, 0 < h → A * h ^ (1 / 3 : ℝ) ≤ M → ∀ W : Set ℝ, IsClosed W → x ∈ W →
        eLpNorm (fun q : Ω × S => windowOutput (k h q.1) W (fun z => B q.2 z + g z) x -
          (B q.2 x + g x)) 2 (P.prod Q) ≤ ENNReal.ofReal (C * h ^ (1 / 3 : ℝ)) := by
  obtain ⟨D, n, hD, H⟩ := t M
  refine ⟨momentConst D n, momentConst_pos hD n, fun S _ Q _ B hB A g hg h x hh hM W hW hx => ?_⟩
  have mB (z : ℝ) : Measurable fun s => B s z := (measurable_pi_apply z).comp hB.measurable
  have mH : Measurable fun (q : Ω × S) z => B q.2 z + g z :=
    measurable_pi_iff.2 fun z => ((mB z).comp measurable_snd).add_const _
  have mX := (window_meas ((meas h hh).comp measurable_fst) (fun q => cont h hh q.1) mH
    (fun q => (hB.continuous q.2).add hg.continuous) ⟨x, hx⟩ x).sub
      (((mB x).comp measurable_snd).add_const (g x))
  refine moment_of_tail mX.aestronglyMeasurable hD (by positivity) fun u hu => ?_
  refine le_trans (measure_mono ?_) (H S Q B hB A g hg h x u hh hM hu)
  intro q hq c
  apply hq
  exact (c x ⟨le_rfl, by linarith [Real.rpow_pos_of_pos hh (2 / 3)]⟩ W hW hx).2.1

end TetrominoDeposition.Goe.Supply
