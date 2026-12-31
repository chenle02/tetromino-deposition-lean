/-
Le Chen. The logarithmic bounds follow from a gain at each price. The gain is proved here for
sticky fractions of at least a power of 1/log s. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.WidePrices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Mix

open Graphical Cell Competition Ages

universe v

variable {S : Type v} [MeasurableSpace S] {X : Diagram S} {s u : ℝ} {n : ℕ}

def lattice (α : unitInterval) (s : ℝ) : Time := (s / (α:ℝ)).toNNReal

lemma score_line (X : Diagram S) (s u : ℝ) (y : ℤ) (ω : S) :
    X.score 0 s u y ω = X.d * scoreFromZero X.N (marks ∘ X.B) .output (u/X.d) y
      (X.physical s) ω - X.drift*s := by
  unfold Diagram.score scoreFromZero
  rw [TetrominoDeposition.Speed.slab_zero_eq]
  rfl

lemma scale_pos (X : Diagram S) : 0 < X.d := Real.sqrt_pos.2 X.pos

lemma spread_line (X : Diagram S) (s u : ℝ) (n : ℕ) :
    spread X s u n = X.d * siteSpread X.law X.N X.B (X.physical s) (u/X.d) n := by
  unfold spread siteSpread
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [score_line,score_line,show (∀ a b c : ℝ, X.d*a - c - (X.d*b - c) = X.d*(a-b)) from
    fun a b c => by ring,abs_mul,abs_of_pos (scale_pos X)]
  rfl

lemma fluct_line (X : Diagram S) (s u : ℝ) :
    X.fluct s u = X.d * scoreMAD X.law X.N X.B (X.physical s) (u/X.d) := by
  let Y := scoreFromZero X.N (marks ∘ X.B) .output (u/X.d) 0 (X.physical s)
  have hi : Integrable Y X.law := score_int X.clocks (X.physical s) 0 (u/X.d)
  have hm : X.mean s u = X.d * (∫ ω, Y ω ∂X.law) - X.drift*s := by
    unfold Diagram.mean
    rw [integral_congr_ae (Eventually.of_forall fun ω => score_line X s u 0 ω),
      integral_sub (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const]
    simp
  unfold Diagram.fluct scoreMAD
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [score_line,hm,show (∀ a b c : ℝ, X.d*a - c - (X.d*b - c) = X.d*(a-b)) from
    fun a b c => by ring,abs_mul,abs_of_pos (scale_pos X)]

/-- Nearby outputs have a common input, with one cutoff for all fractions. -/
theorem uniform_inputs : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s u : ℝ), 1 ≤ s →
      ∀ j : ℕ, 1 ≤ j → (j:ℝ)*(1+X.fluct s u)^2 ≤ c*s →
        X.law.real {ω | ¬sameInput (X.N ω) (X.B ω) (X.physical s) j (u/X.d)} ≤ 1/4 := by
  obtain ⟨C,hC,hf⟩ := uniformMeeting.{v}
  let K := 8*(C+1)
  have hK : 8 ≤ K := by unfold K; linarith
  refine ⟨1/(8*(C+1)*(1+2*K)^2),by positivity,?_,?_⟩
  · rw [div_le_one (by positivity)]
    nlinarith [mul_nonneg hC.le (sq_nonneg (1+2*K))]
  intro S _ X s u hs j hj hj'
  let L := X.fluct s u
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  have hi : Integrable (fun ω => X.score 0 s u 0 ω - X.mean s u) X.law := by
    refine Integrable.sub (((score_int X.clocks (X.physical s) 0 (u/X.d)).const_mul X.d).sub
      (integrable_const (X.drift*s)) |>.congr ?_) (integrable_const _)
    exact Eventually.of_forall fun ω => (score_line X s u 0 ω).symm
  have ht : X.law.real {ω | K*(1+L) < |X.score 0 s u 0 ω - X.mean s u|} ≤ 1/K :=
    absolute_tail hi (by positivity) (by
      change L ≤ _
      field_simp
      linarith)
  have hb : X.law.real {ω | X.score 0 s u 0 ω ∉
      Icc (X.mean s u - K*(1+L)) (X.mean s u - K*(1+L) + 2*K*(1+L))} ≤ 1/K := by
    refine (measureReal_mono fun ω hω => ?_).trans ht
    change K*(1+L) < _
    by_contra! hh
    obtain ⟨h₁,h₂⟩ := abs_le.mp hh
    exact hω ⟨by linarith,by linarith⟩
  have hm := hf S X 0 (fun _ _ => false) (Or.inl rfl) (fixed_order X.clocks) u s s hs le_rfl
    j hj _ _ (1/K) (by positivity) hb
  dsimp only at hm
  have hz : X.physical (s-s) = 0 := by
    unfold Diagram.physical
    rw [sub_self,zero_div,Real.toNNReal_zero]
  rw [hz] at hm
  have hs' : 0 < s := by linarith
  have hw : (j:ℝ)*(1+2*K*(1+L))^2/s ≤ 1/(8*(C+1)) := by
    have h₁ : (1+2*K*(1+L))^2 ≤ ((1+2*K)*(1+L))^2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) j)
    have h₃ := mul_le_mul_of_nonneg_left hj' (sq_nonneg (1+2*K))
    rw [div_le_iff₀ hs']
    refine h₂.trans ?_
    have e : (1+2*K)^2*(1/(8*(C+1)*(1+2*K)^2)*s) = 1/(8*(C+1))*s := by field_simp
    rw [e] at h₃
    linarith
  have hq : C*(1/K + (j:ℝ)*(1+2*K*(1+L))^2/s) ≤ 1/4 := by
    have : C*(1/K + (j:ℝ)*(1+2*K*(1+L))^2/s) ≤ C*(1/K + 1/(8*(C+1))) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hw _) hC.le
    refine this.trans ?_
    unfold K
    rw [← two_mul,mul_one_div,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  refine (real_event_le ?_).trans (hm.trans hq)
  filter_upwards [search_event X.clocks.1] with ω hn
  intro hbad he
  exact hbad (same_of_meeting hn.1 bot_le he)

/-- The spatial difference at one time from the gain at each price. -/
lemma spread_of_pay {c w δ : ℝ} (hw : 0 < w) (hd : 0 ≤ δ) (hw' : X.d*w ≤ 1)
    (hc : ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s u : ℝ), 1 ≤ s →
      ∀ j : ℕ, 1 ≤ j → (j:ℝ)*(1+X.fluct s u)^2 ≤ c*s →
        X.law.real {ω | ¬sameInput (X.N ω) (X.B ω) (X.physical s) j (u/X.d)} ≤ 1/4)
    (hs : 1 ≤ s) (hp : WidePay.{v} X.α (X.physical s) w δ) (u : ℝ) (hn : 2 ≤ n)
    (hn' : (n:ℝ)*(1+X.fluct s u)^2 ≤ c*s) :
    (X.α:ℝ)*(w*δ)*((n:ℝ)-1) ≤ 32*(spread X s u n*(1+spread X s u n)) := by
  have hd₀ := scale_pos X
  have hα : X.d^2 = X.α := Real.sq_sqrt X.pos.le
  have hp' (Y : Diagram S) (ha : Y.α = X.α) (v : ℝ) (hv : 0 ≤ v)
      (hY : (n:ℝ)*(1+Y.fluct s v)^2 ≤ c*s) :
      (X.α:ℝ)*(w*δ)*((n:ℝ)-1) ≤ 32*(spread Y s v n*(1+spread Y s v n)) := by
    have hdY : Y.d = X.d := by unfold Diagram.d; rw [ha]
    have htY : Y.physical s = X.physical s := by unfold Diagram.physical; rw [ha]
    have hh := wide_spread Y.clocks hw hd (T:=Y.physical s) (u:=v/Y.d) (by omega : 1 ≤ n)
      (fun j hj hjn => hc S Y s v hs j hj ((mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hjn.le) (sq_nonneg _)).trans hY))
      (by rw [htY]; exact hp S Y.law Y.N Y.B (ha ▸ Y.clocks) (v/Y.d)
            (div_nonneg hv (scale_pos Y).le))
    dsimp only at hh
    rw [spread_line]
    generalize hJe : siteSpread Y.law Y.N Y.B (Y.physical s) (v/Y.d) n = J at hh ⊢
    rw [hdY]
    have hJ : 0 ≤ J := hJe ▸ spread_nonneg _ _ _ _ _ _
    have h₁ := mul_le_mul_of_nonneg_left hh (sq_nonneg X.d)
    rw [← hα]
    have h₂ : X.d*J*(X.d*w) ≤ X.d*J*1 := mul_le_mul_of_nonneg_left hw' (by positivity)
    linarith
  rcases le_total 0 u with hu|hu
  · exact hp' X rfl u hu hn'
  let Y : Diagram S := ⟨X.α,X.pos,X.law,inferInstance,_,_,
    reflect_inputs (shifted_inputs X.clocks n)⟩
  obtain ⟨hL,hJ⟩ := reverse_spread X.clocks (X.physical s) (u/X.d) n
  have e₁ : Y.fluct s (-u) = X.fluct s u := by
    rw [fluct_line,fluct_line]
    change X.d*scoreMAD X.law _ _ (X.physical s) (-u/X.d) = _
    rw [neg_div]
    exact congrArg (X.d * ·) hL
  have e₂ : spread Y s (-u) n = spread X s u n := by
    rw [spread_line,spread_line]
    change X.d*siteSpread X.law _ _ (X.physical s) (-u/X.d) n = _
    rw [neg_div]
    exact congrArg (X.d * ·) hJ
  have hh := hp' Y rfl (-u) (neg_nonneg.mpr hu) (by rw [e₁]; exact hn')
  rwa [e₂] at hh

/-- A gain at every price of a mesh, large enough for the logarithmic scale. -/
def GoodPay (c : ℝ) (α : unitInterval) (s : ℝ) : Prop :=
  ∃ w δ : ℝ, 0 < w ∧ 0 ≤ δ ∧ √(α:ℝ)*w ≤ 1 ∧ c*logGain α s^2 ≤ (α:ℝ)*(w*δ) ∧
    WidePay.{v} α (lattice α s) w δ

lemma log_large (K : ℝ) : ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → K ≤ Real.log (2+s) := by
  refine ⟨max 1 (Real.exp K),le_max_left _ _,fun s hs => ?_⟩
  have h := le_trans (le_max_right _ _) hs
  exact (Real.le_log_iff_exp_le (by linarith [Real.exp_pos K])).mpr (by linarith)

lemma log_power {c : ℝ} (hc : 0 < c) :
    ∃ s₀ : ℝ, 1 ≤ s₀ ∧ ∀ s : ℝ, s₀ ≤ s → Real.log (2+s)^8 < c*s := by
  have ht := Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 8 one_ne_zero
  obtain ⟨a,ha⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hc))
  refine ⟨max 1 a,le_max_left _ _,fun s hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hs
  have hh : Real.log (2+s)^8 / (1*(2+s) + -2) < c := ha (2+s) (by linarith)
  rw [show 1*(2+s) + -2 = s by ring] at hh
  exact (div_lt_iff₀ (by linarith : 0 < s)).mp hh

lemma logGain_range {α : unitInterval} (hx : 2 ≤ Real.log (2+s)) :
    0 < logGain α s ∧ logGain α s ≤ 1 ∧ 1 ≤ logGain α s * Real.log (2+s)^4 := by
  set x := Real.log (2+s)
  have hx' : 0 < x := by linarith
  have ha := α.2.1
  have hb := α.2.2
  have h₁ : (α:ℝ)/x ≤ 1/2 := by
    rw [div_le_div_iff₀ hx' (by norm_num)]
    linarith
  have h₂ : (1:ℝ)/x^4 ≤ 1/2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num) hx 4
    linarith
  have h₃ : 0 ≤ (α:ℝ)/x := by positivity
  have h₄ : 0 < (1:ℝ)/x^4 := by positivity
  change 0 < (α:ℝ)/x + 1/x^4 ∧ (α:ℝ)/x + 1/x^4 ≤ 1 ∧ 1 ≤ ((α:ℝ)/x + 1/x^4)*x^4
  refine ⟨by linarith,by linarith,?_⟩
  rw [add_mul,one_div_mul_cancel (by positivity)]
  have : 0 ≤ (α:ℝ)/x*x^4 := by positivity
  linarith

/-- E:power-first from E:power-spatial-first, at one time. -/
lemma first_of_spatial {c d L q x : ℝ} (hc : 0 < c) (h1 : c ≤ 1) (hd : 0 < d) (hL : 0 ≤ L)
    (hs : 1 ≤ s) (hq : 0 < q) (hq' : q ≤ 1) (hx : 1 ≤ q*x^4) (hb : x^8 < c*d/96*s)
    (hj : ∀ n : ℕ, 2 ≤ n → (n:ℝ)*(1+L)^2 ≤ d*s →
      ∃ J : ℝ, 0 ≤ J ∧ J ≤ 2*L ∧ c*((n:ℝ)-1)*q^2 ≤ J*(1+J)) :
    (c*d/96)^((1:ℝ)/4) * s^((1:ℝ)/4) * √q ≤ L := by
  have hs' : 0 < s := by linarith
  have hℓ : 1 ≤ 1/q := (one_le_div hq).mpr hq'
  have hr : (1/q)^2 ≤ x^8 := by
    have h₁ : 1/q ≤ x^4 := (div_le_iff₀ hq).mpr (by linarith)
    refine (pow_le_pow_left₀ (by positivity) h₁ 2).trans_eq (by ring)
  have h₄ := remove_one hL (cutoff_fourth hL hℓ hs'.le hc h1 hd fun n hn hn' => ?_)
    (hr.trans_lt hb)
  · have h₅ : c*d/96*s*q^2 ≤ L^4 := by
      have := mul_le_mul_of_nonneg_right h₄ (sq_nonneg q)
      rwa [mul_assoc (L^4),← mul_pow,one_div_mul_cancel hq.ne',one_pow,mul_one] at this
    have hk : 0 < c*d/96 := by positivity
    refine le_of_pow_le_pow_left₀ (n:=4) (by norm_num) hL ?_
    have e (y : ℝ) (hy : 0 ≤ y) : (y^((1:ℝ)/4))^4 = y := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hy]
      norm_num
    rw [mul_pow,mul_pow,e _ hk.le,e _ hs'.le,show √q^4 = (√q^2)^2 by ring,Real.sq_sqrt hq.le]
    exact h₅
  · obtain ⟨J,hJ,hJ',hh⟩ := hj n hn hn'
    refine ⟨J,hJ,hJ',?_⟩
    rw [one_div,inv_pow,← div_eq_mul_inv]
    exact (le_div_iff₀ (by positivity)).mpr hh

/-- L:power-log follows from a gain at each price. -/
theorem uniformLog_of (h : ∃ c s₀ : ℝ, 0 < c ∧ ∀ (α : unitInterval), 0 < (α:ℝ) → ∀ s : ℝ,
    s₀ ≤ s → GoodPay.{v} c α s) : UniformLog.{v} := by
  obtain ⟨c₁,s₁,hc₁,hp⟩ := h
  obtain ⟨d,hd,hd',hi⟩ := uniform_inputs.{v}
  let c := min (c₁/32) 1
  have hc : 0 < c := lt_min (by positivity) zero_lt_one
  have hc' : c ≤ 1 := min_le_right _ _
  have hc₂ : c ≤ c₁/32 := min_le_left _ _
  obtain ⟨s₂,hs₂,hl⟩ := log_large 2
  obtain ⟨s₃,hs₃,hb⟩ := log_power (show 0 < c*d/96 by positivity)
  let k := (c*d/96)^((1:ℝ)/4)
  have hk : 0 < k := Real.rpow_pos_of_pos (by positivity) _
  let e := min k (min c d)
  have he : 0 < e := lt_min hk (lt_min hc hd)
  refine ⟨e,max s₁ (max s₂ s₃),he,hs₂.trans ((le_max_left _ _).trans (le_max_right _ _)),?_⟩
  intro S _ X s u hs
  obtain ⟨h₁,h'⟩ := max_le_iff.mp hs
  obtain ⟨h₂,h₃⟩ := max_le_iff.mp h'
  have hs1 : 1 ≤ s := hs₂.trans h₂
  obtain ⟨hq,hq',hx⟩ := logGain_range (α:=X.α) (hl s h₂)
  have hL : 0 ≤ X.fluct s u := integral_nonneg fun _ => abs_nonneg _
  obtain ⟨w,δ,hw,hδ,hw',hg,hpay⟩ := hp X.α X.pos s h₁
  have key (n : ℕ) (hn : 2 ≤ n) (hn' : (n:ℝ)*(1+X.fluct s u)^2 ≤ d*s) :
      c*((n:ℝ)-1)*logGain X.α s^2 ≤ spread X s u n*(1+spread X s u n) := by
    have hn₁ : (0:ℝ) ≤ (n:ℝ)-1 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hh := spread_of_pay hw hδ hw' hi hs1 hpay u hn hn'
    have h₄ := mul_le_mul_of_nonneg_right hg hn₁
    have h₅ := mul_le_mul_of_nonneg_right hc₂ (mul_nonneg hn₁ (sq_nonneg (logGain X.α s)))
    linarith
  constructor
  · have hh := first_of_spatial hc hc' hd hL hs1 hq hq' hx (hb s h₃)
      fun n hn hn' => ⟨spread X s u n,integral_nonneg fun _ => abs_nonneg _,?_,key n hn hn'⟩
    · refine le_trans ?_ hh
      have : e ≤ k := min_le_left _ _
      gcongr
    · rw [spread_line,fluct_line]
      have := mul_le_mul_of_nonneg_left (spread_upper X.clocks (X.physical s) (u/X.d) n)
        (scale_pos X).le
      linarith
  · intro n hn hn'
    have hn₁ : (0:ℝ) ≤ (n:ℝ)-1 := by
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h₄ : e ≤ c := (min_le_right _ _).trans (min_le_left _ _)
    have h₅ : e ≤ d := (min_le_right _ _).trans (min_le_right _ _)
    refine le_trans ?_ (key n hn (hn'.trans (mul_le_mul_of_nonneg_right h₅ (by linarith))))
    gcongr

/-- The gain for fractions of at least the inverse cube of the logarithm. -/
theorem moderate_pay : ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ s : ℝ, s₀ ≤ s → 1 ≤ (α:ℝ)*Real.log (2+s)^3 → GoodPay.{v} c α s := by
  obtain ⟨c,t₀,hc,ht₀,hf⟩ := narrow_pay.{v}
  refine ⟨c/128,max 1 t₀,by positivity,le_max_left _ _,?_⟩
  intro α ha s hs hx
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hs
  have hs' : 0 < s := by linarith
  have hb := α.2.2
  have e : ((lattice α s : Time):ℝ) = s/α := Real.coe_toNNReal _ (by positivity)
  have hT : s ≤ s/α := by
    rw [le_div_iff₀ ha]
    nlinarith
  have hw := hf α (lattice α s) (by rw [e]; linarith)
  refine ⟨1/2,_,by norm_num,by positivity,?_,?_,hw⟩
  · have := Real.sqrt_le_one.mpr hb
    linarith
  rw [e]
  set x := Real.log (2+s)
  have hx₀ : 0 < x := Real.log_pos (by linarith)
  have hx₁ : x ≤ 2+s := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hy₀ : 0 < Real.log (2+s/α) := Real.log_pos (by linarith)
  have hy : Real.log (2+s/α) ≤ 4*x := by
    have h₃ : s/α ≤ s*x^3 := by
      rw [div_le_iff₀ ha]
      nlinarith
    have h₄ : x^3 ≤ (2+s)^3 := pow_le_pow_left₀ hx₀.le hx₁ 3
    have h₅ : 2+s/α ≤ (2+s)^4 := by
      have h₆ : s*x^3 ≤ s*(2+s)^3 := mul_le_mul_of_nonneg_left h₄ hs'.le
      have h₇ : (1:ℝ) ≤ (2+s)^3 := one_le_pow₀ (by linarith)
      nlinarith
    refine (Real.log_le_log (by positivity) h₅).trans_eq ?_
    rw [Real.log_pow]
    norm_num
    rfl
  have hq : logGain α s ≤ 2*((α:ℝ)/x) := by
    change (α:ℝ)/x + 1/x^4 ≤ _
    have : 1/x^4 ≤ (α:ℝ)/x := by
      rw [div_le_div_iff₀ (by positivity) hx₀]
      nlinarith
    linarith
  have hq₀ : 0 ≤ logGain α s := by
    change 0 ≤ (α:ℝ)/x + 1/x^4
    positivity
  have h₃ : c/128*logGain α s^2 ≤ c/128*(2*((α:ℝ)/x))^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ hq 2) (by positivity)
  have h₄ : c*(α:ℝ)/(4*x)^2 ≤ c*(α:ℝ)/Real.log (2+s/α)^2 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hy₀.le hy 2)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (α:ℝ)/2 by positivity)
  refine h₃.trans (le_trans (le_of_eq ?_) (h₅.trans_eq (by ring)))
  field_simp
  norm_num

end TetrominoDeposition.Mix
