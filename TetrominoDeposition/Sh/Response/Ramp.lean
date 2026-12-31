/-
Le Chen. T:sh-order. A slope that stops at distance r, its second differences and
the offers of chosen paths. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.SlabResponseClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Cell Endgame Endgame.Curvature

universe u

namespace Response

variable {ρ v p : ℝ} {n : Counts} {s : Time} {X : Profile ℝ} {r : ℕ}

lemma ramp_zero (r : ℕ) (p : ℝ) (X : Profile ℝ) : shifted r p X 0 = X 0 := by
  simp [shifted]

lemma ramp_cap (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (r : ℕ) (X : Profile ℝ) (p : ℝ) :
    slabGain ρ v n full s 0 (shifted r p X) ≤ slabGain ρ v n full s 0 X + |p| * r := by
  have h := run_compare (s := s) (U := shifted r p X) (V := X) (z := |p| * r) hρ hn
    fun x _ _ => add_le_add le_rfl ((le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (clamp_bound r x) (abs_nonneg p))))
  rw [Gains.gain_eq, Gains.gain_eq, ramp_zero]
  linarith only [h]

lemma ramp_min (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (r : ℕ) (X : Profile ℝ) (p : ℝ) :
    2 * slabGain ρ v n full s 0 X ≤
      slabGain ρ v n full s 0 (shifted r p X) + slabGain ρ v n full s 0 (shifted r (-p) X) := by
  obtain ⟨x, a, ha, he⟩ := Gains.run_win hρ hn s 0 X
  have h₁ := Gains.run_ge hρ hn ha (shifted r p X)
  have h₂ := Gains.run_ge hρ hn ha (shifted r (-p) X)
  simp only [Gains.gain_eq, ramp_zero]
  change X x + p * overlap (-r) r x + a ≤ _ at h₁
  change X x + -p * overlap (-r) r x + a ≤ _ at h₂
  linarith only [he, h₁, h₂]

lemma ramp_comp (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n) (r : ℕ) (X : Profile ℝ) (hp : 0 ≤ p) :
    slabGain ρ v n full s 0 (shifted r p X) + slabGain ρ v n full s 0 (shifted r (-p) X) ≤
      slabGain ρ v n full s 0 (tilted p X) + slabGain ρ v n full s 0 (tilted (-p) X) := by
  obtain ⟨x, a, ha, ea⟩ := Gains.run_win hρ hn s 0 (shifted r p X)
  obtain ⟨y, c, hc, ec⟩ := Gains.run_win hρ hn s 0 (shifted r (-p) X)
  have h := mul_le_mul_of_nonneg_left (clamp_pair r x y) hp
  have h0 (q : ℝ) : tilted q X 0 = X 0 := by simp [tilted]
  simp only [Gains.gain_eq, ramp_zero, h0]
  change _ = X x + p * overlap (-r) r x + a at ea
  change _ = X y + -p * overlap (-r) r y + c at ec
  have k₁ : X x + p * x + a ≤ _ := Gains.run_ge hρ hn ha (tilted p X)
  have k₂ : X x + -p * x + a ≤ _ := Gains.run_ge hρ hn ha (tilted (-p) X)
  have k₃ : X y + p * y + c ≤ _ := Gains.run_ge hρ hn hc (tilted p X)
  have k₄ : X y + -p * y + c ≤ _ := Gains.run_ge hρ hn hc (tilted (-p) X)
  rcases le_total (y : ℝ) x with hi | hi
  · rw [abs_of_nonneg (sub_nonneg.mpr hi)] at h
    linarith only [ea, ec, h, k₁, k₄]
  · rw [abs_of_nonpos (sub_nonpos.mpr hi)] at h
    linarith only [ea, ec, h, k₂, k₃]

/-! ### The price of a chosen path -/

def cost (c B e : ℝ) (i : ℤ) : ℝ := Real.exp (c * (|(i : ℝ)| / B ^ 2 + e / B))

lemma cost_ramp {H c B e : ℝ} (i : ℤ) (hc : 0 < c) (hb : 0 < B) (hH : 0 < H) (he : 0 ≤ e)
    (hr : 4 * H / c ^ 2 * B ^ 2 ≤ r) :
    H / B * |(i : ℝ) - overlap (-r) r i| + e ≤ ((1 + 1 / c) * B) * cost c B e i := by
  have hr' : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr
  let x := c * (|(i : ℝ)| / B ^ 2 + e / B)
  have hx : x = c * |(i : ℝ)| / B ^ 2 + c * e / B := by unfold x; ring
  have p₁ : 0 ≤ c * |(i : ℝ)| / B ^ 2 := by positivity
  have p₂ : 0 ≤ c * e / B := by positivity
  have hq : e ≤ B / c * cost c B e i := by
    have h : c * e / B ≤ cost c B e i := by
      change _ ≤ Real.exp x
      linarith only [Real.add_one_le_exp x, hx, p₁]
    rw [div_le_iff₀ hb] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith only [h]
  have hi : (c * |(i : ℝ)| / B ^ 2) ^ 2 ≤ 4 * cost c B e i := by
    have h : c * |(i : ℝ)| / B ^ 2 ≤ 2 * Real.exp (x / 2) := by
      linarith only [Real.add_one_le_exp (x / 2), hx, p₁, p₂]
    apply (pow_le_pow_left₀ p₁ h 2).trans_eq
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    norm_num [cost, x]
  have ha := (mul_le_mul_of_nonneg_left hr
    (abs_nonneg ((i : ℝ) - overlap (-r) r i))).trans (clamp_error hr' i)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at ha
  rw [div_pow, mul_pow, sq_abs, div_le_iff₀ (by positivity)] at hi
  have hj : H / B * |(i : ℝ) - overlap (-r) r i| ≤ B * cost c B e i := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    apply le_of_mul_le_mul_left _ (show 0 < 4 * B ^ 2 by positivity)
    linarith only [ha, hi]
  exact (add_le_add hj hq).trans_eq (by ring)

lemma ramp_offer {H c B q : ℝ} {i : ℤ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (hn : good n)
    (hq : (q : WithBot ℝ) ≤ best ρ n full 0 s i 0) (hc : 0 < c) (hb : 0 < B) (hH : 0 < H)
    (hr : 4 * H / c ^ 2 * B ^ 2 ≤ r) (hp : |p| = H / B) (X : Profile ℝ) :
    X i - X 0 + (p * i - ((1 + 1 / c) * B) * cost c B (max (s * v - q) 0) i) ≤
      slabGain ρ v n full s 0 (shifted r p X) := by
  have hne : best ρ n full 0 s i 0 ≠ ⊥ := fun h => by rw [h] at hq; simp at hq
  obtain ⟨a, ha⟩ := WithBot.ne_bot_iff_exists.mp hne
  rw [← ha, WithBot.coe_le_coe] at hq
  have hm : X i + p * overlap (-r) r i + a ≤ _ := Gains.run_ge hρ hn ha.symm (shifted r p X)
  have h := cost_ramp i hc hb hH (le_max_right (s * v - q) 0) hr
  have h₁ := le_abs_self (p * ((i : ℝ) - overlap (-r) r i))
  rw [abs_mul, hp] at h₁
  rw [Gains.gain_eq, ramp_zero]
  linarith only [h₁, h, hm, hq, le_max_left (s * v - q) 0]

/-! ### Second differences along the ramp -/

section Change
variable {Ω : Type*} {g : Ω × Profile ℝ → ℝ}

def ramp (g : Ω × Profile ℝ → ℝ) (r : ℕ) (w : Ω × Profile ℝ) (x : ℝ) : ℝ :=
  g (w.1, shifted r x w.2)

def change (g : Ω × Profile ℝ → ℝ) (r : ℕ) (p : ℝ) (w : Ω × Profile ℝ) : ℝ := bend (ramp g r w) p

lemma move_change (g : Ω × Profile ℝ → ℝ) (r : ℕ) (x p : ℝ) (w : Ω × Profile ℝ) :
    change g r p (move r x w) = ramp g r w (x + p) + ramp g r w (x - p) - 2 * ramp g r w x := by
  simp only [change, bend, move, ramp, shift_add, sub_eq_add_neg, add_zero]

lemma change_double (g : Ω × Profile ℝ → ℝ) (r : ℕ) (x p : ℝ) (w : Ω × Profile ℝ) :
    change g r (2 * p) (move r x w) = change g r p (move r (x + p) w) +
      2 * change g r p (move r x w) + change g r p (move r (x - p) w) := by
  simp only [move_change, add_sub_cancel_right, sub_add_cancel,
    show x + p + p = x + 2 * p by ring, show x - p - p = x - 2 * p by ring]
  ring

end Change

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}
  {g : Ω × Profile ℝ → ℝ} {T h x : ℝ}

lemma change_bounds (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g)
    {w : Ω × Profile ℝ} (hn : good (N w.1)) (r : ℕ) (p : ℝ) :
    0 ≤ change g r p w ∧ change g r p w ≤ 2 * |p| * r := by
  simp only [change, bend, ramp, shift_zero, hg.eq _ _ hn]
  have h (q : ℝ) := ramp_cap (v := v) (s := s) hρ hn r w.2 q
  have hm := h (-p)
  rw [abs_neg] at hm
  exact ⟨by linarith only [ramp_min (v := v) (s := s) hρ hn r w.2 p], by linarith only [h p, hm]⟩

lemma change_le (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g) {w : Ω × Profile ℝ}
    (hn : good (N w.1)) (r : ℕ) (hp : 0 ≤ p) :
    change g r p w ≤ g (w.1, tilted p w.2) + g (w.1, tilted (-p) w.2) -
      2 * g (w.1, tilted 0 w.2) := by
  have h0 : tilted 0 w.2 = w.2 := by funext i; simp [tilted]
  simp only [change, bend, ramp, shift_zero, h0, hg.eq _ _ hn]
  linarith only [ramp_comp (v := v) (s := s) hρ hn r w.2 hp]

lemma ramp_meas (hg : Measurable g) (r : ℕ) (x : ℝ) : Measurable fun w => ramp g r w x :=
  hg.comp (move_meas r x)

lemma change_meas (hg : Measurable g) (r : ℕ) (p : ℝ) : Measurable (change g r p) :=
  ((ramp_meas hg r p).add (ramp_meas hg r (-p))).sub (measurable_const.mul (ramp_meas hg r 0))

omit [IsProbabilityMeasure ν] in
lemma good_first (hN : Clocks P N) : ∀ᵐ w ∂P.prod ν, good (N w.1) :=
  Measure.quasiMeasurePreserving_fst.ae (depth_and_good hN).2

lemma change_int (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g) (r : ℕ)
    (p x : ℝ) : Integrable (fun w => change g r p (move r x w)) (P.prod ν) := by
  refine (integrable_const (2 * |p| * (r : ℝ))).mono'
    ((change_meas hg.meas r p).comp (move_meas r x)).aestronglyMeasurable ?_
  filter_upwards [good_first hN] with w hw
  have h := change_bounds hρ hg (w := move r x w) hw r p
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma center_int (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g) (r : ℕ)
    (p : ℝ) : Integrable (change g r p) (P.prod ν) := by
  simpa [move, Function.comp_def] using change_int (ν := ν) hN hρ hg r p 0

lemma ramp_int (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g)
    (hf : MemLp g 2 (P.prod ν)) (r : ℕ) (p : ℝ) :
    Integrable (fun w => ramp g r w p) (P.prod ν) := by
  refine ((hf.integrable one_le_two).norm.add (integrable_const (|p| * (r : ℝ)))).mono'
    (ramp_meas hg.meas r p).aestronglyMeasurable ?_
  filter_upwards [good_first hN] with w hn
  have h₁ := ramp_cap (v := v) (s := s) hρ hn r w.2 p
  have h₂ := ramp_cap (v := v) (s := s) hρ hn r (shifted r p w.2) (-p)
  rw [shift_add, add_neg_cancel, shift_zero, abs_neg] at h₂
  simp only [← hg.eq _ _ hn] at h₁ h₂
  change |g (w.1, shifted r p w.2)| ≤ |g (w.1, w.2)| + |p| * r
  exact abs_le.mpr ⟨by linarith only [h₂, neg_le_abs (g (w.1, w.2))],
    by linarith only [h₁, le_abs_self (g (w.1, w.2))]⟩

/-- Integrate the walk first, for the given start and reward. -/
lemma offer_mean {Θ : Type*} [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ]
    (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hg : Reads ρ v N s g)
    (hf : MemLp g 2 (P.prod ν)) {c H B : ℝ} (hc : 0 < c) (hb : 0 < B) (hH : 0 < H)
    (hr : 4 * H / c ^ 2 * B ^ 2 ≤ r) (hp : |p| = H / B) {Z : Ω × Θ → ℤ} {Q : Ω × Θ → ℝ}
    (hq : ∀ᵐ w ∂P.prod μ, (Q w : WithBot ℝ) ≤ best ρ (N w.1) full 0 s (Z w) 0)
    (hz : Integrable (fun w => (Z w : ℝ)) (P.prod μ))
    (he : Integrable (fun w => cost c B (max (s * v - Q w) 0) (Z w)) (P.prod μ)) :
    p * (∫ w, (Z w : ℝ) ∂P.prod μ) -
      ((1 + 1 / c) * B) * (∫ w, cost c B (max (s * v - Q w) 0) (Z w) ∂P.prod μ) ≤
      ∫ w, ramp g r w p ∂P.prod ν := by
  have hi := ramp_int hN hρ hg hf r p
  let G := fun ω => ∫ X, ramp g r (ω, X) p ∂ν
  rw [integral_prod _ hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hz.const_mul p) (he.const_mul _)]
  have hG : (∫ w, G w.1 ∂P.prod μ) = ∫ ω, G ω ∂P := by
    rw [integral_fun_fst G, probReal_univ, one_smul]
  refine le_trans ?_ hG.le
  apply integral_mono_ae ((hz.const_mul p).sub (he.const_mul _))
    (hi.integral_prod_left.comp_fst μ)
  filter_upwards [hq, Measure.quasiMeasurePreserving_fst.ae (depth_and_good hN).2,
    Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae] with w hq' hn hi'
  obtain ⟨hiZ, hZ⟩ := Gaussian.walk_mean hw (Z w)
  obtain ⟨hi0, h0⟩ := Gaussian.walk_mean hw 0
  let y := p * Z w - ((1 + 1 / c) * B) * cost c B (max (s * v - Q w) 0) (Z w)
  have hs : Integrable (fun X : Profile ℝ => X (Z w) - X 0) ν := hiZ.sub hi0
  have hy : (∫ X : Profile ℝ, X (Z w) - X 0 + y ∂ν) = y := by
    rw [integral_add hs (integrable_const y), integral_sub hiZ hi0, hZ, h0,
      sub_zero, zero_add, integral_const, probReal_univ, one_smul]
  refine hy.symm.trans_le (integral_mono (hs.fun_add (integrable_const y)) hi'
    fun X => ?_)
  change X (Z w) - X 0 + y ≤ g (w.1, shifted r p X)
  rw [hg.eq _ _ hn]
  exact ramp_offer hρ hn hq' hc hb hH hr hp X

end Response
end TetrominoDeposition.Sh
