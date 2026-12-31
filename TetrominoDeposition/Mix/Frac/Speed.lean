/-
Le Chen. Proof of `SpeedContinuous`, and of unit E3. Two durations are compared with one constant
at every positive fraction (F1). The comparison passes to fraction zero by the limit of the means.
So the speed exists on [0,1] with the same error, and is a uniform limit in the fraction.
-/
module

public import TetrominoDeposition.Mix.Frac.ScoreLimit
public import TetrominoDeposition.Mix.Frac.Exists
import TetrominoDeposition.Mix.Bridge
import TetrominoDeposition.Mix.ScoreBias
import TetrominoDeposition.Cell.Bits
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.Frac

open Graphical Cell
open Ages (Diagram)

universe u

/-- The mean m_s(u) at fraction α, read on some model. -/
def mixMean (α : unitInterval) (v : ℝ) (s : Time) : ℝ :=
  let h := mix_exists.{0} α
  let _ := h.choose_spec.choose
  ∫ ω, value √(α : ℝ) (h.choose_spec.choose_spec.choose_spec.choose_spec.choose ω)
    (h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose ω) v 0 s
      ∂h.choose_spec.choose_spec.choose

lemma coord_growth (x : Fin 1 → ℝ) : |x 0| ≤ 1 * (1 + ‖x‖) ^ 1 := by
  have := norm_le_pi_norm x 0
  rw [Real.norm_eq_abs] at this
  linarith

/-- The mean is that of the chosen model, on every space. -/
lemma mean_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {N : Ω → Counts} {W : Ω → Noise} (h : MixNoise α P N W) (v : ℝ)
    (s : Time) : ∫ ω, value √(α : ℝ) (N ω) (W ω) v 0 s ∂P = mixMean α v s := by
  let e := mix_exists.{0} α
  let _ := e.choose_spec.choose
  have := e.choose_spec.choose_spec.choose_spec.choose
  exact tendsto_nhds_unique tendsto_const_nhds (growth_limit (a := fun _ => (α : ℝ))
    (P := fun _ => P) (N := fun _ => N) (W := fun _ => W) (fun _ => α.2.1) (fun _ => α.2.2)
    tendsto_const_nhds (fun _ => h)
    e.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
    (fun _ : Fin 1 => v) (fun _ => 0) s (F := fun x => x 0) (continuous_apply 0) coord_growth)

/-- The mean is continuous in the fraction on [0,1]. -/
lemma mean_cont (v : ℝ) (s : Time) : Continuous fun α => mixMean α v s := by
  refine continuous_iff_seqContinuous.mpr fun α β h => ?_
  choose S i P hP N W hM using fun k => mix_exists.{0} (α k)
  obtain ⟨S',i',Q,hQ,N',W',hM'⟩ := mix_exists.{0} β
  have := growth_limit (fun k => (α k).2.1) (fun k => (α k).2.2)
    ((continuous_subtypeVal.tendsto β).comp h) hM hM' (fun _ : Fin 1 => v) (fun _ => 0) s
    (F := fun x => x 0) (continuous_apply 0) coord_growth
  rw [← mean_eq hM']
  exact this.congr fun k => mean_eq (hM k) v s

/-- For a diagram it is the library's mean. -/
lemma mean_diagram {Ω : Type*} [MeasurableSpace Ω] (X : Diagram Ω) (v : ℝ) (s : Time) :
    X.mean s v = mixMean X.α v s := by
  rw [← mean_eq (sticky_mix X) v s, Diagram.mean]
  refine integral_congr_ae ?_
  filter_upwards [(Bridge.stickyBridge Ω X).2] with ω h
  have := (h.2 0 s 0 v).1
  rw [zero_add] at this
  exact this.csSup_eq.symm

/-- The error of the mean at duration s. -/
def bias (s : ℝ) : ℝ := √(s * Real.log (2 + s)) / s

lemma bias_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ bias s := div_nonneg (Real.sqrt_nonneg _) hs

lemma bias_tendsto : Tendsto bias atTop (𝓝 0) := by
  have h2 : Tendsto (fun s : ℝ => 2 + s) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
  have h1 : Tendsto (fun s : ℝ => Real.log (2 + s) / (2 + s)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h2
  have h3 : Tendsto (fun s : ℝ => 2 / s + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id |>.add_const 1
  have h4 := (Real.continuous_sqrt.tendsto _).comp (h1.mul h3)
  rw [zero_mul, Real.sqrt_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  have h2s : 2 + s ≠ 0 := by linarith
  rw [bias, comp_apply, ← Real.sqrt_sq hs.le, ← Real.sqrt_div' _ (sq_nonneg _),
    Real.sqrt_sq hs.le]
  congr 1
  field_simp

/-- **Two durations, one constant for all fractions in [0,1].** -/
theorem mean_compare (U : ℝ) (hU : 0 ≤ U) : ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval) (v : ℝ),
    |v| ≤ U → ∀ s t : Time, 1 ≤ s → 1 ≤ t →
      |mixMean α v s / s - mixMean α v t / t| ≤ C * (bias s + bias t) := by
  obtain ⟨C,hC,use⟩ := uniformScore.{0} U hU
  have pos (α : unitInterval) (h : 0 < (α : ℝ)) (v : ℝ) (hv : |v| ≤ U) (s t : Time)
      (hs : 1 ≤ s) (ht : 1 ≤ t) :
      |mixMean α v s / s - mixMean α v t / t| ≤ C * (bias s + bias t) := by
    obtain ⟨S,i,P,hP,N,B,hm⟩ := bits_exist.{0} α
    let X : Diagram S := ⟨α,h,P,hP,N,B,hm⟩
    obtain ⟨-,hu,-⟩ := use S X
    obtain ⟨-,-,-,up,low⟩ := hu v hv
    have one (s : Time) (hs : 1 ≤ s) : 0 ≤ X.speed v - mixMean α v s / s ∧
        X.speed v - mixMean α v s / s ≤ C * bias s := by
      have hs' : (1 : ℝ) ≤ s := hs
      have p : (0 : ℝ) < s := by linarith
      have e : X.speed v - mixMean α v s / s = (s * X.speed v - X.mean s v) / s := by
        rw [mean_diagram]
        field_simp
        rfl
      rw [e]
      refine ⟨div_nonneg (by linarith [up s p.le]) p.le,?_⟩
      rw [bias, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (low s hs') p.le
    have a := one s hs
    have b := one t ht
    have hs0 := mul_nonneg hC.le (bias_nonneg s.2)
    have ht0 := mul_nonneg hC.le (bias_nonneg t.2)
    rw [mul_add, abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  refine ⟨C,hC,fun α v hv s t hs ht => ?_⟩
  have closed : IsClosed {α : unitInterval |
      |mixMean α v s / s - mixMean α v t / t| ≤ C * (bias s + bias t)} :=
    isClosed_le (((mean_cont v s).div_const _).sub ((mean_cont v t).div_const _)).abs
      continuous_const
  have dense : Dense {α : unitInterval | 0 < (α : ℝ)} := by
    have : {α : unitInterval | 0 < (α : ℝ)} = {0}ᶜ := by
      ext α
      exact unitInterval.pos_iff_ne_zero
    rw [this]
    exact dense_compl_singleton 0
  have sub : {α : unitInterval | 0 < (α : ℝ)} ⊆ {α : unitInterval |
      |mixMean α v s / s - mixMean α v t / t| ≤ C * (bias s + bias t)} :=
    fun α h => pos α h v hv s t hs ht
  exact closed.closure_subset_iff.mpr sub (dense α)

lemma bias_time : Tendsto (fun s : Time => bias s) atTop (𝓝 0) :=
  bias_tendsto.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)

/-- The speed exists at every fraction, with one error for all fractions. -/
theorem speed_exists : ∃ g : unitInterval → ℝ → ℝ, ∀ U : ℝ, 0 ≤ U → ∃ C : ℝ, 0 < C ∧
    ∀ (α : unitInterval) (v : ℝ), |v| ≤ U → ∀ s : Time, 1 ≤ s →
      |mixMean α v s / s - g α v| ≤ C * bias s := by
  have lim (α : unitInterval) (v : ℝ) :
      ∃ x, Tendsto (fun s : Time => mixMean α v s / s) atTop (𝓝 x) := by
    obtain ⟨C,hC,h⟩ := mean_compare |v| (abs_nonneg v)
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.mpr fun ε hε => ?_)
    have small : ∀ᶠ s : Time in atTop, bias s < ε / (2 * C) :=
      bias_time.eventually_lt_const (by positivity)
    obtain ⟨T,hT⟩ := eventually_atTop.mp (small.and (eventually_ge_atTop 1))
    refine ⟨T,fun s hs => ?_⟩
    have a := hT s hs
    have b := hT T le_rfl
    refine (h α v le_rfl s T a.2 b.2).trans_lt ?_
    calc C * (bias s + bias T) < C * (ε / (2 * C) + ε / (2 * C)) :=
          mul_lt_mul_of_pos_left (add_lt_add a.1 b.1) hC
      _ = ε := by field_simp; ring
  choose g hg using lim
  refine ⟨g,fun U hU => ?_⟩
  obtain ⟨C,hC,h⟩ := mean_compare U hU
  refine ⟨C,hC,fun α v hv s hs => ?_⟩
  have l1 : Tendsto (fun t : Time => |mixMean α v s / s - mixMean α v t / t|) atTop
      (𝓝 |mixMean α v s / s - g α v|) := (tendsto_const_nhds.sub (hg α v)).abs
  have l2 : Tendsto (fun t : Time => C * (bias s + bias t)) atTop (𝓝 (C * (bias s + 0))) :=
    (bias_time.const_add _).const_mul C
  rw [add_zero] at l2
  refine le_of_tendsto_of_tendsto l1 l2 ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  exact h α v hv s t hs ht

/-- A score at one slope is read on the model too. -/
lemma score_model {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α : unitInterval} {v : ℝ} {G : Ω → ℝ≥0 → ℝ} (h : IsScore α v P G) :
    ∃ N W, MixNoise α P N W ∧ ∀ᵐ ω ∂P, ∀ s, G ω s = value √(α : ℝ) (N ω) (W ω) v 0 s := by
  rcases h with ⟨h0,N,B,H,hm,hH,e⟩ | ⟨h0,N,W,H,hm,hH,e⟩
  · let X : Diagram Ω := ⟨α,h0,P,inferInstance,N,B,hm⟩
    refine ⟨eClocks X,sNoise X,sticky_mix X,?_⟩
    filter_upwards [sticky_value X hH] with ω hω s
    rw [e]
    have := hω 0 s
    rwa [Int.cast_zero, mul_zero, sub_zero] at this
  · refine ⟨N,W,by rw [h0]; exact brownian_mix hm,?_⟩
    filter_upwards [brownian_value hm hH] with ω hω s
    rw [e, h0, Real.sqrt_zero]
    have := hω 0 s
    rwa [Int.cast_zero, mul_zero, sub_zero] at this

/-- **The second clause of E3.** -/
theorem speedContinuous : SpeedContinuous.{u} := by
  obtain ⟨g,hg⟩ := speed_exists
  have lim (α : unitInterval) (v : ℝ) :
      Tendsto (fun s : Time => mixMean α v s / s) atTop (𝓝 (g α v)) := by
    obtain ⟨C,-,h⟩ := hg |v| (abs_nonneg v)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (by simpa using bias_time.const_mul C))
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact h α v le_rfl s hs
  have speed (α : unitInterval) : ScoreSpeed.{u} α (g α) := by
    intro v S _ P _ G hG
    obtain ⟨N,W,hM,e⟩ := score_model hG
    have es (s : Time) : (fun ω => G ω s) =ᵐ[P]
        fun ω => value √(α : ℝ) (N ω) (W ω) v 0 s := e.mono fun ω h => h s
    refine ⟨fun s => (integrable_congr (es s)).mpr (growth_value α.2.2 hM
      (F := fun x : Fin 1 → ℝ => x 0) (continuous_apply 0) coord_growth
      (fun _ => v) (fun _ => 0) s).1,(lim α v).congr fun s => ?_⟩
    rw [integral_congr_ae (es s), mean_eq hM]
  have cont (v : ℝ) : Continuous fun α => g α v := by
    obtain ⟨C,-,h⟩ := hg |v| (abs_nonneg v)
    have unif : TendstoUniformly (fun (s : Time) α => mixMean α v s / s) (fun α => g α v)
        atTop := by
      refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
      have small : ∀ᶠ s : Time in atTop, C * bias s < ε := by
        have := bias_time.const_mul C
        rw [mul_zero] at this
        exact this.eventually_lt_const hε
      filter_upwards [small, eventually_ge_atTop 1] with s h1 h2 α
      rw [dist_comm]
      exact (h α v le_rfl s h2).trans_lt h1
    exact unif.continuous (Frequently.of_forall fun s => (mean_cont v s).div_const _)
  have lip (α : unitInterval) (v w : ℝ) : |g α v - g α w| ≤ |v - w| := by
    have closed : IsClosed {α : unitInterval | |g α v - g α w| ≤ |v - w|} :=
      isClosed_le ((cont v).sub (cont w)).abs continuous_const
    have dense : Dense {α : unitInterval | 0 < (α : ℝ)} := by
      have : {α : unitInterval | 0 < (α : ℝ)} = {0}ᶜ := by
        ext α
        exact unitInterval.pos_iff_ne_zero
      rw [this]
      exact dense_compl_singleton 0
    refine closed.closure_subset_iff.mpr (fun α h => ?_) (dense α)
    obtain ⟨S,i,P,hP,N,B,hm⟩ := bits_exist.{0} α
    let X : Diagram S := ⟨α,h,P,hP,N,B,hm⟩
    have sp (v : ℝ) : X.speed v = g α v := by
      obtain ⟨C,-,use⟩ := uniformScore.{0} |v| (abs_nonneg v)
      have := ((use S X).2.1 v le_rfl).2.2.1.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
      refine tendsto_nhds_unique this ((lim α v).congr fun s => ?_)
      exact congrArg (· / (s : ℝ)) (mean_diagram X v s).symm
    obtain ⟨C,-,use⟩ := uniformScore.{0} 0 le_rfl
    have := (use S X).2.2.2.1 v w
    rwa [sp, sp] at this
  refine ⟨g,speed,?_⟩
  rw [continuous_iff_continuousAt]
  rintro ⟨α,v⟩
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have b : Tendsto (fun p : unitInterval × ℝ => |p.2 - v| + |g p.1 v - g α v|) (𝓝 (α,v))
      (𝓝 0) := by
    have : Continuous fun p : unitInterval × ℝ => |p.2 - v| + |g p.1 v - g α v| :=
      (continuous_snd.sub continuous_const).abs.add
        (((cont v).comp continuous_fst).sub continuous_const).abs
    simpa using this.tendsto (α,v)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) b
  calc ‖g p.1 p.2 - g α v‖ = |(g p.1 p.2 - g p.1 v) + (g p.1 v - g α v)| := by
        rw [Real.norm_eq_abs]; congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (lip _ _ _) le_rfl)

/-- **Unit E3.** -/
theorem fractionLimits : FractionLimits.{u} := ⟨scoreLimits,speedContinuous⟩

end TetrominoDeposition.Mix.Frac
