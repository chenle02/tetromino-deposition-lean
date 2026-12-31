/-
Le Chen. The bounds of `UniformScore` (L:power-score) at every fraction in [0,1], fraction
zero included, read on the model `MixNoise`. They pass to fraction zero by the limits of unit
E3.
-/
module

public import TetrominoDeposition.Mix.Frac.Speed
public import TetrominoDeposition.Mix.ScoreTarget
import TetrominoDeposition.Mix.Bridge
import TetrominoDeposition.Mix.ScoreBias
import TetrominoDeposition.Cell.Bits

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.ZeroScore

open Graphical Cell Frac
open Ages (Diagram)

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {W : Ω → Noise}

/-- For a diagram the score is the largest reward, at all durations, sites and slopes. -/
lemma score_value {S : Type*} [MeasurableSpace S] (X : Diagram S) : ∀ᵐ ω ∂X.law,
    ∀ (s : Time) (v : ℝ) (y : ℤ),
      X.score 0 s v y ω = value √(X.α : ℝ) (eClocks X ω) (sNoise X ω) v y s := by
  filter_upwards [(Bridge.stickyBridge S X).2] with ω h s v y
  have := (h.2 0 s y v).1
  rw [zero_add] at this
  exact this.csSup_eq.symm

lemma gradient_score {S : Type*} [MeasurableSpace S] (X : Diagram S) (s v : ℝ) (y : ℤ) (ω : S) :
    X.gradient 0 s v y ω = X.score 0 s v (y+1) ω - X.score 0 s v y ω + v := by
  have hd : X.d ≠ 0 := (Real.sqrt_pos.mpr X.pos).ne'
  have e : X.d * (v / X.d) = v := mul_div_cancel₀ v hd
  change X.d * (lineScore (X.N ω) (marks (X.B ω)) (y+1) (X.slab 0 s) .output (v / X.d) -
    lineScore (X.N ω) (marks (X.B ω)) y (X.slab 0 s) .output (v / X.d) + v / X.d) = _
  rw [Diagram.score, Diagram.score, mul_add, e]
  ring

/-- **The passage to fraction zero.** A bound for the mean of a continuous function of finitely many
scores, with a right side continuous in the fraction, holds on [0,1] if it holds on (0,1]. -/
theorem transfer {m : ℕ} (v : Fin m → ℝ) (y : Fin m → ℤ) (s : Time) {F : (Fin m → ℝ) → ℝ}
    (hF : Continuous F) {C : ℝ} {p : ℕ} (hC : ∀ x, |F x| ≤ C * (1 + ‖x‖) ^ p)
    {R : unitInterval → ℝ} (hR : Continuous R)
    (pos : ∀ (S : Type) [MeasurableSpace S] (X : Diagram S),
      ∫ ω, F (fun j => X.score 0 s (v j) (y j) ω) ∂X.law ≤ R X.α) (h : MixNoise α P N W) :
    ∫ ω, F (fun j => value √(α : ℝ) (N ω) (W ω) (v j) (y j) s) ∂P ≤ R α := by
  have dense : Dense {β : unitInterval | 0 < (β : ℝ)} := by
    have : {β : unitInterval | 0 < (β : ℝ)} = {0}ᶜ := by
      ext β
      exact unitInterval.pos_iff_ne_zero
    rw [this]
    exact dense_compl_singleton 0
  obtain ⟨b,hb,lim⟩ := mem_closure_iff_seq_limit.mp (dense α)
  choose S i Q hQ N' B hm using fun k => bits_exist.{0} (b k)
  let X (k : ℕ) : Diagram (S k) := ⟨b k,hb k,Q k,hQ k,N' k,B k,hm k⟩
  have L := growth_limit (fun k => (b k).2.1) (fun k => (b k).2.2)
    ((continuous_subtypeVal.tendsto α).comp lim) (fun k => sticky_mix (X k)) h v y s hF hC
  refine le_of_tendsto_of_tendsto' L ((hR.tendsto α).comp lim) fun k => ?_
  refine le_of_eq_of_le (integral_congr_ae ?_) (pos (S k) (X k))
  filter_upwards [score_value (X k)] with ω e
  exact congrArg F (funext fun j => (e s (v j) (y j)).symm)

lemma growth_abs (x : Fin 2 → ℝ) (c : ℝ) : |(|x 1 - x 0 + c|)| ≤ (2 + |c|) * (1 + ‖x‖) ^ 1 := by
  have h₀ := norm_le_pi_norm x 0
  have h₁ := norm_le_pi_norm x 1
  rw [Real.norm_eq_abs] at h₀ h₁
  have h₂ : |x 1 - x 0 + c| ≤ |x 1| + |x 0| + |c| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  rw [abs_abs, pow_one]
  nlinarith [abs_nonneg c, norm_nonneg x, mul_nonneg (abs_nonneg c) (norm_nonneg x)]

/-- The score at one slope and duration is integrable. -/
lemma score_int (h : MixNoise α P N W) (v : ℝ) (y : ℤ) (s : Time) :
    Integrable (fun ω => value √(α : ℝ) (N ω) (W ω) v y s) P :=
  (growth_value α.2.2 h (F := fun x : Fin 1 → ℝ => x 0) (continuous_apply 0) coord_growth
    (fun _ => v) (fun _ => y) s).1

/-- **E:power-gradient.** The gradient of the score, with the slope included. -/
theorem gradient_mean (h : MixNoise α P N W) (v : ℝ) (y : ℤ) (s : Time) :
    ∫ ω, |value √(α : ℝ) (N ω) (W ω) v (y+1) s - value √(α : ℝ) (N ω) (W ω) v y s + v| ∂P ≤
      4 * (Real.exp 1 + 1) + |v| := by
  refine transfer (fun _ : Fin 2 => v) ![y,y+1] s (F := fun x => |x 1 - x 0 + v|) (by fun_prop)
    (growth_abs · v) (R := fun _ => 4 * (Real.exp 1 + 1) + |v|) continuous_const ?_ h
  intro S _ X
  obtain ⟨C,-,use⟩ := uniformScore.{0} 0 le_rfl
  refine le_of_eq_of_le (integral_congr_ae (.of_forall fun ω => ?_)) ((use S X).1 v s y s.2).2
  exact congrArg abs (gradient_score X s v y ω).symm

/-- **The increments of the mean.** -/
theorem mean_step (U : ℝ) (hU : 0 ≤ U) (α : unitInterval) {v : ℝ} (hv : |v| ≤ U) {r s : Time}
    (hrs : r ≤ s) : 0 ≤ mixMean α v s - mixMean α v r ∧
      mixMean α v s - mixMean α v r ≤ stickyGain U * (s - r) := by
  obtain ⟨C,-,use⟩ := uniformScore.{0} U hU
  obtain ⟨S,i,P,hP,N,W,h⟩ := mix_exists.{0} α
  have e := mean_eq h v s
  have a := transfer (fun _ : Fin 1 => v) (fun _ => 0) s (F := fun x => x 0) (continuous_apply 0)
    coord_growth (R := fun β => mixMean β v r + stickyGain U * (s - r))
    ((mean_cont v r).add continuous_const) (fun S _ X => by
      have := (((use S X).2.1 v hv).1 r s r.2 hrs).2
      rw [mean_diagram X v r] at this
      change X.mean s v ≤ _
      linarith) h
  have b := transfer (fun _ : Fin 1 => v) (fun _ => 0) s (F := fun x => -x 0)
    (continuous_apply 0).neg (fun x => by rw [abs_neg]; exact coord_growth x)
    (R := fun β => -mixMean β v r) (mean_cont v r).neg (fun S _ X => by
      have := (((use S X).2.1 v hv).1 r s r.2 hrs).1
      rw [mean_diagram X v r] at this
      rw [integral_neg]
      change -X.mean s v ≤ _
      linarith) h
  rw [integral_neg] at b
  constructor <;> linarith

/-- **E:power-path-exp for the flat score.** The exponential moment about the mean. -/
theorem exp_mean (U : ℝ) (hU : 0 ≤ U) (h : MixNoise α P N W) {v : ℝ} (hv : |v| ≤ U) (y : ℤ)
    (s : Time) {θ : ℝ} (hθ : |θ| ≤ 1 / (2 * stickyGain U)) :
    let Y := fun ω => Real.exp (θ * (value √(α : ℝ) (N ω) (W ω) v y s - mixMean α v s))
    Integrable Y P ∧ ∫ ω, Y ω ∂P ≤ Real.exp ((1 + stickyGain U ^ 2) * θ ^ 2 * s) := by
  intro Y
  obtain ⟨C,-,use⟩ := uniformScore.{0} U hU
  set b := Real.exp ((1 + stickyGain U ^ 2) * θ ^ 2 * s)
  let V := fun ω => value √(α : ℝ) (N ω) (W ω) v y s
  have int : AEStronglyMeasurable V P := (score_int h v y s).aestronglyMeasurable
  -- the cut exponential, without the mean
  have cut (K : ℕ) : ∫ ω, min (K : ℝ) (Real.exp (θ * V ω)) ∂P ≤
      b * Real.exp (θ * mixMean α v s) := by
    refine transfer (fun _ : Fin 1 => v) (fun _ => y) s
      (F := fun x => min (K : ℝ) (Real.exp (θ * x 0))) (by fun_prop) (C := K) (p := 0)
      (fun x => ?_) (R := fun β => b * Real.exp (θ * mixMean β v s))
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul (mean_cont v s)))) ?_ h
    · rw [pow_zero, mul_one, abs_of_nonneg (le_min K.cast_nonneg (Real.exp_pos _).le)]
      exact min_le_left _ _
    · intro S _ X
      obtain ⟨hi,hb⟩ := ((use S X).2.1 v hv).2.1 s θ s.2 hθ y
      have e (ω : S) : Real.exp (θ * X.score 0 s v y ω) = Real.exp (θ * X.mean s v) *
          Real.exp (θ * (X.score 0 s v y ω - X.mean s v)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hi' : Integrable (fun ω => Real.exp (θ * X.score 0 s v y ω)) X.law := by
        simp only [e]; exact hi.const_mul _
      calc _ ≤ ∫ ω, Real.exp (θ * X.score 0 s v y ω) ∂X.law :=
            integral_mono_of_nonneg
              (.of_forall fun ω => le_min K.cast_nonneg (Real.exp_pos _).le) hi'
              (.of_forall fun ω => min_le_right _ _)
        _ = Real.exp (θ * X.mean s v) *
            ∫ ω, Real.exp (θ * (X.score 0 s v y ω - X.mean s v)) ∂X.law := by
          simp only [e]; exact integral_const_mul _ _
        _ ≤ Real.exp (θ * X.mean s v) * b := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
        _ = _ := by rw [mean_diagram X v s, mul_comm]
  have pos (ω : Ω) : 0 ≤ Real.exp (θ * V ω) := (Real.exp_pos _).le
  have meas : AEStronglyMeasurable (fun ω => Real.exp (θ * V ω)) P :=
    Real.continuous_exp.comp_aestronglyMeasurable (int.const_mul θ)
  have cutInt (K : ℕ) : Integrable (fun ω => min (K : ℝ) (Real.exp (θ * V ω))) P := by
    refine Integrable.mono' (integrable_const (K : ℝ))
      ((aestronglyMeasurable_const (b := (K : ℝ))).inf meas) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (le_min K.cast_nonneg (pos ω))]
    exact min_le_left _ _
  have lin : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * V ω)) ∂P ≤
      ENNReal.ofReal (b * Real.exp (θ * mixMean α v s)) := by
    have lim (ω : Ω) : Tendsto (fun K : ℕ => ENNReal.ofReal (min (K : ℝ) (Real.exp (θ * V ω))))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (θ * V ω)))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈Real.exp (θ * V ω)⌉₊] with K hK
      rw [min_eq_right (Nat.ceil_le.mp hK)]
    calc _ = ∫⁻ ω, liminf (fun K : ℕ => ENNReal.ofReal (min (K : ℝ) (Real.exp (θ * V ω))))
            atTop ∂P := lintegral_congr fun ω => (lim ω).liminf_eq.symm
      _ ≤ liminf (fun K : ℕ => ∫⁻ ω, ENNReal.ofReal (min (K : ℝ) (Real.exp (θ * V ω))) ∂P)
            atTop := lintegral_liminf_le' fun K => (cutInt K).aemeasurable.ennreal_ofReal
      _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun c hc => by
        obtain ⟨K,hK⟩ := hc.exists
        refine hK.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (cutInt K)
          (.of_forall fun ω => le_min K.cast_nonneg (pos ω))]
        exact ENNReal.ofReal_le_ofReal (cut K)
  have full : Integrable (fun ω => Real.exp (θ * V ω)) P :=
    (lintegral_ofReal_ne_top_iff_integrable meas (.of_forall pos)).mp
      (lin.trans_lt ENNReal.ofReal_lt_top).ne
  have e : Y = fun ω => Real.exp (-(θ * mixMean α v s)) * Real.exp (θ * V ω) := by
    funext ω
    rw [← Real.exp_add]
    change Real.exp (θ * (V ω - _)) = _
    congr 1; ring
  rw [e]
  refine ⟨full.const_mul _,?_⟩
  rw [integral_const_mul]
  have total : ∫ ω, Real.exp (θ * V ω) ∂P ≤ b * Real.exp (θ * mixMean α v s) := by
    rw [← ofReal_integral_eq_lintegral_ofReal full (.of_forall pos)] at lin
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp lin
  calc _ ≤ Real.exp (-(θ * mixMean α v s)) * (b * Real.exp (θ * mixMean α v s)) :=
        mul_le_mul_of_nonneg_left total (Real.exp_pos _).le
    _ = b * Real.exp (-(θ * mixMean α v s) + θ * mixMean α v s) := by rw [Real.exp_add]; ring
    _ = b := by rw [neg_add_cancel, Real.exp_zero, mul_one]

/-! ### The speed -/

/-- g is the limit of the mean per unit of time at the fraction α. -/
def IsSpeed (α : unitInterval) (g : ℝ → ℝ) : Prop :=
  ∀ v, Tendsto (fun s : Time => mixMean α v s / s) atTop (𝓝 (g v))

lemma speed_unique {g f : ℝ → ℝ} (hg : IsSpeed α g) (hf : IsSpeed α f) : g = f :=
  funext fun v => tendsto_nhds_unique (hg v) (hf v)

/-- For a diagram the speed is the library's. -/
lemma speed_diagram {S : Type*} [MeasurableSpace S] (X : Diagram S) : IsSpeed X.α X.speed := by
  intro v
  obtain ⟨C,-,use⟩ := uniformScore |v| (abs_nonneg v)
  refine (((use S X).2.1 v le_rfl).2.2.1.comp
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)).congr fun s => ?_
  exact congrArg (· / (s : ℝ)) (mean_diagram X v s)

/-- The Brownian heights exist on every realization of the clocks. -/
lemma heights_exist (h : BrownianClocks P N W) (v : ℝ) : ∃ H, BrownianHeights P N W v H := by
  obtain ⟨V,mV,hV⟩ := noiseConstruction 0
  refine ⟨fun ω => V (N ω,W ω,fun x => v * (x : ℝ)),fun i t => ?_,?_⟩
  · exact (mV i t).comp (h.1.1.prodMk (h.2.1.prodMk measurable_const))
  · filter_upwards [(depth_and_good (N := N) (P := P) h.1).2, (brownian_mix h).cadlag] with ω hn hw
    intro i
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (hV _ hn _ hw fun x => v * (x : ℝ)).1 i
    exact ⟨h₁,h₂,h₃,fun t ht hr => by rw [h₄ t ht hr, add_zero]⟩

/-- The speed of the statements at fraction zero is the limit of the means. -/
lemma speed_zero {g : ℝ → ℝ} (hg : ScoreSpeed.{u} 0 g) : IsSpeed 0 g := by
  intro v
  obtain ⟨S,i,P,hP,N,W,h⟩ := brownian_exists.{u}
  obtain ⟨H,hH⟩ := heights_exist h v
  have G : IsScore 0 v P fun ω s => H ω 0 s := Or.inr ⟨rfl,N,W,H,h,hH,fun _ _ => rfl⟩
  refine (hg v S P _ G).2.congr fun s => ?_
  have h' : MixNoise ((0 : unitInterval) : ℝ) P N W := brownian_mix h
  rw [← mean_eq h' v s]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [brownian_value h hH] with ω e
  have := e 0 s
  rw [Int.cast_zero, mul_zero, sub_zero] at this
  rw [this]
  simp

/-- One continuous family of speeds. -/
lemma speed_family : ∃ g : unitInterval → ℝ → ℝ, (∀ β, IsSpeed β (g β)) ∧
    ∀ v, Continuous fun β => g β v := by
  obtain ⟨g,hg⟩ := speed_exists
  have small (C : ℝ) : Tendsto (fun s : Time => C * bias s) atTop (𝓝 0) := by
    simpa using bias_time.const_mul C
  refine ⟨g,fun β v => ?_,fun v => ?_⟩
  · obtain ⟨C,-,h⟩ := hg |v| (abs_nonneg v)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (small C))
    filter_upwards [eventually_ge_atTop 1] with s hs
    exact h β v le_rfl s hs
  · obtain ⟨C,-,h⟩ := hg |v| (abs_nonneg v)
    refine TendstoUniformly.continuous (F := fun (s : Time) β => mixMean β v s / s) (p := atTop)
      (Metric.tendstoUniformly_iff.mpr fun ε hε => ?_)
      (Frequently.of_forall fun s => (mean_cont v s).div_const _)
    filter_upwards [(small C).eventually_lt_const hε, eventually_ge_atTop 1] with s h1 h2 β
    rw [dist_comm]
    exact (h β v le_rfl s h2).trans_lt h1

/-- **The mean and the speed.** The mean is at most s g(v), and the bias is of order √(s log s). -/
theorem mean_bias (U : ℝ) (hU : 0 ≤ U) : ∃ C : ℝ, 0 < C ∧ ∀ (α : unitInterval) (g : ℝ → ℝ),
    IsSpeed α g → ∀ v, |v| ≤ U → (∀ s : Time, mixMean α v s ≤ s * g v) ∧
      ∀ s : Time, 1 ≤ s → s * g v - mixMean α v s ≤ C * √(s * Real.log (2 + s)) := by
  obtain ⟨C,hC,use⟩ := uniformScore.{0} U hU
  obtain ⟨f,hf,cont⟩ := speed_family
  refine ⟨C,hC,fun α g hg v hv => ?_⟩
  obtain rfl := speed_unique hg (hf α)
  obtain ⟨S,i,P,hP,N,W,h⟩ := mix_exists.{0} α
  have sp (S : Type) [MeasurableSpace S] (X : Diagram S) : X.speed v = f X.α v :=
    congrFun (speed_unique (speed_diagram X) (hf X.α)) v
  refine ⟨fun s => ?_,fun s hs => ?_⟩
  · rw [← mean_eq h v s]
    refine transfer (fun _ : Fin 1 => v) (fun _ => 0) s (F := fun x => x 0) (continuous_apply 0)
      coord_growth (R := fun β => s * f β v) (continuous_const.mul (cont v)) (fun S _ X => ?_) h
    rw [← sp S X]
    exact ((use S X).2.1 v hv).2.2.2.1 s s.2
  · have := transfer (fun _ : Fin 1 => v) (fun _ => 0) s (F := fun x => -x 0)
      (continuous_apply 0).neg (fun x => by rw [abs_neg]; exact coord_growth x)
      (R := fun β => C * √(s * Real.log (2 + s)) - s * f β v)
      (continuous_const.sub (continuous_const.mul (cont v))) (fun S _ X => by
        have := ((use S X).2.1 v hv).2.2.2.2 s hs
        rw [← sp S X, integral_neg]
        change -X.mean s v ≤ _
        linarith) h
    rw [integral_neg, mean_eq h v s] at this
    linarith

/-- The speed is 1-Lipschitz, and its value at slope zero is at most 1 + 8 (e+1). Convexity and
|v| ≤ g v at fraction zero are in the unit `BrownianStrict`. -/
theorem speed_lip {g : ℝ → ℝ} (hg : IsSpeed α g) :
    (∀ v w, |g v - g w| ≤ |v - w|) ∧ g 0 ≤ 1 + 8 * (Real.exp 1 + 1) := by
  obtain ⟨C,hC,use⟩ := uniformScore.{0} 0 le_rfl
  obtain ⟨f,hf,cont⟩ := speed_family
  obtain rfl := speed_unique hg (hf α)
  have dense : Dense {β : unitInterval | 0 < (β : ℝ)} := by
    have : {β : unitInterval | 0 < (β : ℝ)} = {0}ᶜ := by
      ext β
      exact unitInterval.pos_iff_ne_zero
    rw [this]
    exact dense_compl_singleton 0
  have all {A : Set unitInterval} (hA : IsClosed A) (pos : ∀ (S : Type) [MeasurableSpace S]
      (X : Diagram S), X.α ∈ A) (β : unitInterval) : β ∈ A := by
    refine hA.closure_subset_iff.mpr (fun β h => ?_) (dense β)
    obtain ⟨S,i,P,hP,N,B,hm⟩ := bits_exist.{0} β
    exact pos S ⟨β,h,P,hP,N,B,hm⟩
  have sp (S : Type) [MeasurableSpace S] (X : Diagram S) : X.speed = f X.α :=
    speed_unique (speed_diagram X) (hf X.α)
  refine ⟨fun v w => ?_,?_⟩
  · refine all (A := {β | |f β v - f β w| ≤ |v - w|})
      (isClosed_le ((cont v).sub (cont w)).abs continuous_const) (fun S _ X => ?_) α
    change |f X.α v - f X.α w| ≤ _
    rw [← sp S X]
    exact (use S X).2.2.2.1 v w
  · refine all (A := {β | f β 0 ≤ 1 + 8 * (Real.exp 1 + 1)})
      (isClosed_le (cont 0) continuous_const) (fun S _ X => ?_) α
    change f X.α 0 ≤ _
    rw [← sp S X]
    exact (use S X).2.2.2.2.2

end TetrominoDeposition.Mix.ZeroScore
