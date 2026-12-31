/-
Le Chen. Statement A: UniformGrowth from a gain at each price with a loss
s^(-ρ), ρ < 3/4, in place of the logarithms of L:power-log (Chapter 14). The gain is proved here for
α ≥ s^(-1/3), so only smaller fractions remain. Book, Chapter 13 (L:power-early).
-/
module

public import TetrominoDeposition.Mix.GrowthTarget
public import TetrominoDeposition.Mix.ScoreTarget
public import TetrominoDeposition.Mix.LogReduction

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Competition Ages

universe v

/-- A gain at every price of a mesh of width w, with a loss of at most s^(-ρ). -/
def RoughPay (ρ c : ℝ) (α : unitInterval) (s : ℝ) : Prop :=
  ∃ w δ : ℝ, 0 < w ∧ 0 ≤ δ ∧ √(α:ℝ)*w ≤ 1 ∧ c*s^(-ρ) ≤ (α:ℝ)*(w*δ) ∧
    WidePay.{v} α (lattice α s) w δ

/-- The first absolute moment at every slope, from a gain with the loss s^(-ρ). -/
theorem first_of_rough {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (h : ∃ c s₀ : ℝ, 0 < c ∧ ∀ (α : unitInterval), 0 < (α:ℝ) → ∀ s : ℝ, s₀ ≤ s →
      RoughPay.{v} ρ c α s) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s u : ℝ),
      s₀ ≤ s → c * s^((1-ρ)/4) ≤ X.fluct s u := by
  obtain ⟨c₁,s₁,hc₁,hp⟩ := h
  obtain ⟨d,hd,-,hi⟩ := uniform_inputs.{v}
  let c := min (c₁/32) 1
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hc' : c ≤ 1 := min_le_right _ _
  have hc₂ : c ≤ c₁/32 := min_le_left _ _
  have hk : 0 < c*d/96 := by positivity
  obtain ⟨s₂,hs₂⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (show 0 < 1-ρ by linarith)).eventually
    (eventually_gt_atTop (1/(c*d/96))))
  refine ⟨(c*d/96)^((1:ℝ)/4),max 1 (max s₁ s₂),Real.rpow_pos_of_pos hk _,le_max_left _ _,?_⟩
  intro S _ X s u hs
  obtain ⟨hs1,h'⟩ := max_le_iff.mp hs
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h'
  have hs' : 0 < s := by linarith
  have hL : 0 ≤ X.fluct s u := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨w,δ,hw,hδ,hw',hg,hpay⟩ := hp X.α X.pos s h₁
  have hq : 0 < s^(-(ρ/2)) := Real.rpow_pos_of_pos hs' _
  have hq' : s^(-(ρ/2)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have e₁ : (s^(-(ρ/2)))^2 = s^(-ρ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs'.le]; congr 1; push_cast; ring
  have e₂ : s^(-(ρ/2))*(s^(ρ/8))^4 = 1 := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hs'.le,← Real.rpow_add hs']
    convert Real.rpow_zero s using 2
    push_cast; ring
  have e₃ : (s^(ρ/8))^8 < c*d/96*s := by
    have h₃ : (s^(ρ/8))^8 = s^ρ := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hs'.le]; congr 1; push_cast; ring
    have h₄ : s^ρ*s^(1-ρ) = s := by
      rw [← Real.rpow_add hs']; convert Real.rpow_one s using 2; ring
    have h₅ := (div_lt_iff₀ hk).mp (hs₂ s h₂)
    rw [h₃]
    calc s^ρ = s^ρ*1 := (mul_one _).symm
      _ < s^ρ*(s^(1-ρ)*(c*d/96)) := mul_lt_mul_of_pos_left h₅ (Real.rpow_pos_of_pos hs' _)
      _ = c*d/96*(s^ρ*s^(1-ρ)) := by ring
      _ = _ := by rw [h₄]
  have key (n : ℕ) (hn : 2 ≤ n) (hn' : (n:ℝ)*(1+X.fluct s u)^2 ≤ d*s) :
      c*((n:ℝ)-1)*(s^(-(ρ/2)))^2 ≤ spread X s u n*(1+spread X s u n) := by
    have hn₁ : (0:ℝ) ≤ (n:ℝ)-1 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hh := spread_of_pay hw hδ hw' hi hs1 hpay u hn hn'
    have h₄ := mul_le_mul_of_nonneg_right hg hn₁
    have h₅ := mul_le_mul_of_nonneg_right hc₂
      (mul_nonneg hn₁ (Real.rpow_nonneg hs'.le (-ρ)))
    rw [e₁]
    linarith
  have hh := first_of_spatial hc hc' hd hL hs1 hq hq' e₂.ge e₃
    fun n hn hn' => ⟨spread X s u n,integral_nonneg fun _ => abs_nonneg _,?_,key n hn hn'⟩
  · refine le_trans (le_of_eq ?_) hh
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hs'.le,mul_assoc,← Real.rpow_add hs']
    congr 2; ring
  · rw [spread_line,fluct_line]
    have := mul_le_mul_of_nonneg_left (spread_upper X.clocks (X.physical s) (u/X.d) n)
      (scale_pos X).le
    linarith

/-- The flat score is square integrable, from the exponential moments of F1. -/
lemma score_square (h : UniformScore.{v}) {S : Type v} [MeasurableSpace S] (X : Diagram S)
    {s : ℝ} (hs : 0 ≤ s) : MemLp (X.score 0 s 0 0) 2 X.law := by
  obtain ⟨_,_,h⟩ := h 0 le_rfl
  have hD : 0 < stickyGain 0 := by unfold stickyGain; positivity
  have he := ((h S X).2.1 0 (by simp)).2.1
  have hi := X.score_integrable Speed.lineInput.{v} 0 s 0 0
  let F := fun ω => X.score 0 s 0 0 ω - X.mean s 0
  let θ := 1/(2*stickyGain 0)
  have hθ : 0 < θ := by positivity
  have h₁ : Integrable (fun ω => Real.exp (θ*F ω)) X.law :=
    (he s θ hs (abs_of_pos hθ).le 0).1
  have h₂ : Integrable (fun ω => Real.exp (-θ*F ω)) X.law :=
    (he s (-θ) hs (by rw [abs_neg]; exact (abs_of_pos hθ).le) 0).1
  have hF : MemLp F 2 X.law :=
    (memLp_two_iff_integrable_sq (hi.sub (integrable_const _)).aestronglyMeasurable).mpr
      (integrable_pow_of_integrable_exp_mul hθ.ne' h₁ h₂ 2)
  have := hF.add (memLp_const (X.mean s 0))
  simpa only [F,Pi.add_def,sub_add_cancel] using this

/-- Jensen's inequality for the first absolute moment. -/
lemma fluct_sq_le {S : Type*} [MeasurableSpace S] (X : Diagram S) (s : ℝ)
    (hm : MemLp (X.score 0 s 0 0) 2 X.law) :
    X.fluct s 0 ^ 2 ≤ variance (X.score 0 s 0 0) X.law := by
  have hf : MemLp (fun ω => |X.score 0 s 0 0 ω - X.mean s 0|) 2 X.law :=
    (hm.sub (memLp_const _)).abs
  have h0 := variance_nonneg (fun ω => |X.score 0 s 0 0 ω - X.mean s 0|) X.law
  rw [variance_eq_sub hf] at h0
  rw [variance_eq_integral hm.aemeasurable]
  simp only [Pi.pow_apply, sq_abs] at h0
  change (∫ ω, |X.score 0 s 0 0 ω - X.mean s 0| ∂X.law) ^ 2 ≤
    ∫ ω, (X.score 0 s 0 0 ω - X.mean s 0) ^ 2 ∂X.law
  linarith

/-- Any loss s^(-ρ) with ρ < 3/4 is enough for statement A. -/
theorem growth_of_rough {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 3/4) (hs : UniformScore.{v})
    (h : ∃ c s₀ : ℝ, 0 < c ∧ ∀ (α : unitInterval), 0 < (α:ℝ) → ∀ s : ℝ, s₀ ≤ s →
      RoughPay.{v} ρ c α s) : UniformGrowth.{v} := by
  obtain ⟨c,s₀,hc,hs₀,hf⟩ := first_of_rough h0 (by linarith) h
  refine ⟨(1-ρ)/2,c^2,s₀,by linarith,by positivity,hs₀,fun S _ X s hss => ?_⟩
  have s0 : 0 < s := by linarith
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left₀ (by positivity) (hf S X s 0 hss) 2).trans
    (fluct_sq_le X s (score_square hs X s0.le)))
  rw [mul_pow,← Real.rpow_natCast (s^((1-ρ)/4)),← Real.rpow_mul s0.le]
  congr 2; push_cast; ring

/-- The gain for fractions of at least s^(-1/3), from one rewarded stay. -/
theorem large_pay : ∃ c s₀ : ℝ, 0 < c ∧ ∀ α : unitInterval, 0 < (α:ℝ) → ∀ s : ℝ, s₀ ≤ s →
    s^(-(1/3):ℝ) ≤ (α:ℝ) → RoughPay.{v} (7/10) c α s := by
  obtain ⟨c,t₀,hc,ht₀,hf⟩ := narrow_pay.{v}
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 60 one_ne_zero
  obtain ⟨a,ha⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds one_pos))
  refine ⟨c/8,max 1 (max t₀ a),by positivity,?_⟩
  intro α hα s hs hx
  obtain ⟨hs1,h'⟩ := max_le_iff.mp hs
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h'
  have hs' : 0 < s := by linarith
  have hb := α.2.2
  have e : ((lattice α s : Time):ℝ) = s/α := Real.coe_toNNReal _ (by positivity)
  have hT : s ≤ s/α := by rw [le_div_iff₀ hα]; nlinarith
  have hw := hf α (lattice α s) (by rw [e]; linarith)
  refine ⟨1/2,_,by norm_num,by positivity,?_,?_,hw⟩
  · have := Real.sqrt_le_one.mpr hb
    linarith
  rw [e]
  set x := Real.log (2+s)
  have hx₀ : 0 < x := Real.log_pos (by linarith)
  have hy₀ : 0 < Real.log (2+s/α) := Real.log_pos (by linarith)
  have hlog : x^60 ≤ s := by
    have := ha (2+s) (by linarith)
    rw [show 1*(2+s) + -2 = s by ring,div_lt_one hs'] at this
    exact this.le
  have hx₂ : x^2 ≤ s^((1:ℝ)/30) := by
    refine le_of_pow_le_pow_left₀ (n:=30) (by norm_num) (by positivity) ?_
    have h₃ : (s^((1:ℝ)/30))^30 = s := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hs'.le]
      norm_num
    rw [h₃,← pow_mul]
    exact hlog
  have hy : Real.log (2+s/α) ≤ 2*x := by
    have h₃ : 1/s ≤ (α:ℝ) := by
      refine le_trans ?_ hx
      rw [one_div,← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num)
    have h₄ : s/α ≤ s^2 := by
      rw [div_le_iff₀ hα]
      calc s = s^2*(1/s) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
    refine (Real.log_le_log (by positivity) (show 2+s/α ≤ (2+s)^2 by nlinarith)).trans_eq ?_
    rw [Real.log_pow]; norm_num; rfl
  have hα₂ : s^(-(2/3):ℝ) ≤ (α:ℝ)^2 := by
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hx 2)
    rw [← Real.rpow_natCast,← Real.rpow_mul hs'.le]; norm_num
  have h₅ : s^(-(7/10):ℝ)*x^2 ≤ (α:ℝ)^2 := by
    refine le_trans ?_ hα₂
    calc s^(-(7/10):ℝ)*x^2 ≤ s^(-(7/10):ℝ)*s^((1:ℝ)/30) :=
          mul_le_mul_of_nonneg_left hx₂ (by positivity)
      _ = _ := by rw [← Real.rpow_add hs']; norm_num
  have h₆ : c*(α:ℝ)/(2*x)^2 ≤ c*(α:ℝ)/Real.log (2+s/α)^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hy₀.le hy 2)
  have h₇ := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ (α:ℝ)/2 by positivity)
  refine le_trans ?_ (h₇.trans_eq (by ring))
  have h₈ : (α:ℝ)/2*(c*(α:ℝ)/(2*x)^2) = c/8*((α:ℝ)^2/x^2) := by field_simp; norm_num
  rw [h₈]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr h₅) (by positivity)

/-- What remains for statement A: a gain with the loss s^(-7/10) at the fractions below
s^(-1/3). -/
def SmallGain : Prop :=
  ∃ c s₀ : ℝ, 0 < c ∧ ∀ α : unitInterval, 0 < (α:ℝ) → ∀ s : ℝ, s₀ ≤ s →
    (α:ℝ) < s^(-(1/3):ℝ) → RoughPay.{v} (7/10) c α s

/-- **Unit F4, statement A**, from the gain at small fractions and F1. -/
theorem growth_of_small (h : SmallGain.{v}) (hs : UniformScore.{v}) : UniformGrowth.{v} := by
  obtain ⟨c,s₀,hc,h⟩ := h
  obtain ⟨c',s₁,hc',h'⟩ := large_pay.{v}
  refine growth_of_rough (ρ:=7/10) (by norm_num) (by norm_num) hs
    ⟨min c c',max 1 (max s₀ s₁),lt_min hc hc',fun α hα s hss => ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hss
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp h2
  have hp : 0 ≤ s^(-(7/10):ℝ) := Real.rpow_nonneg (by linarith) _
  rcases lt_or_ge (α:ℝ) (s^(-(1/3):ℝ)) with hx|hx
  · obtain ⟨w,δ,a,b,d,e,f⟩ := h α hα s h₀ hx
    exact ⟨w,δ,a,b,d,(mul_le_mul_of_nonneg_right (min_le_left _ _) hp).trans e,f⟩
  · obtain ⟨w,δ,a,b,d,e,f⟩ := h' α hα s h₁ hx
    exact ⟨w,δ,a,b,d,(mul_le_mul_of_nonneg_right (min_le_right _ _) hp).trans e,f⟩

end TetrominoDeposition.Mix
