/-
Le Chen. L:mix-curvature: the lower bound, from two starts in opposite
directions chosen before the walk. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Respond.Ramp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Mix.Respond

open Graphical (Profile)
open Endgame (deltaWalk)
open Endgame.Curvature

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Age Ω} {ω : Ω} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {r : ℕ}

/-- The direction input bounds the expectation of this quantity
separately at each sign, for the same pair of clocks and auxiliary
coordinate. In this proof B denotes the physical height scale. -/
def price (c B m : ℝ) (i : ℤ) (q : ℝ) :=
  Real.exp (c * (|(i:ℝ)| / B^2 + max 0 (m - q) / B))

lemma price_cost {c B m : ℝ} (i : ℤ) (q : ℝ) (hc : 0 < c) (hb : 0 < B) :
    m - q ≤ B/c * price c B m i q ∧
    (c * |(i:ℝ)| / B^2)^2 ≤ 4 * price c B m i q := by
  let x := c * (|(i:ℝ)| / B^2 + max 0 (m - q) / B)
  have hp : c * |(i:ℝ)| / B^2 ≤ x := by
    unfold x
    rw [mul_add, ← mul_div_assoc]
    exact le_add_of_nonneg_right (by positivity)
  constructor
  · have he : c * max 0 (m - q) / B ≤ Real.exp x := by
      have ht := Real.add_one_le_exp x
      unfold x at *
      rw [mul_div_assoc]
      linarith only [ht, show 0 ≤ c * (|(i:ℝ)| / B^2) by positivity]
    apply (le_max_right 0 (m - q)).trans
    change _ ≤ B/c * Real.exp x
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    rw [div_le_iff₀ hb] at he
    linarith only [he]
  · have he : c * |(i:ℝ)| / B^2 ≤ 2 * Real.exp (x/2) := by
      linarith only [hp, Real.add_one_le_exp (x/2)]
    apply (pow_le_pow_left₀ (by positivity) he 2).trans_eq
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add, add_halves]
    norm_num [price, x]

lemma price_ramp {H c B : ℝ} {r : ℕ} (i : ℤ) (q m : ℝ)
    (hc : 0 < c) (hb : 0 < B) (hH : 0 < H)
    (hr : 4*H/c^2 * B^2 ≤ (r:ℝ)) :
    H/B * |(i:ℝ) - overlap (-r) r i| + (m - q) ≤
      ((1+1/c)*B) * price c B m i q := by
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  obtain ⟨hq,hi⟩ := price_cost (m := m) i q hc hb
  have ha := (mul_le_mul_of_nonneg_left hr
    (abs_nonneg ((i:ℝ) - overlap (-r) r i))).trans (clamp_error hr' i)
  rw [div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ (by positivity)] at ha
  rw [div_pow, mul_pow, sq_abs, div_le_iff₀ (by positivity)] at hi
  have hj : H/B * |(i:ℝ) - overlap (-r) r i| ≤ B * price c B m i q := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    apply le_of_mul_le_mul_left _ (show 0 < 4*B^2 by positivity)
    linarith only [ha,hi]
  exact (add_le_add hj hq).trans_eq (by ring)

omit [MeasurableSpace Ω] in
lemma ramp_offer {i : ℤ} {q : ℝ} {c H p : ℝ} (hn : D.Good ω)
    (hq : (i,q) ∈ D.offers ω)
    (hc : 0 < c) (hb : 0 < D.b) (hH : 0 < H)
    (hr : 4*H/c^2 * D.b^2 ≤ (r:ℝ)) (hp : |p| = H / D.b) (X : Profile ℝ) :
    X i + (p*i - ((1+1/c)*D.b)*price c (D.b) D.mean i q) ≤
      rampValue D r (ω,X) p := by
  have hm := (hn.1 (shifted r p X)).2 (mem_image_of_mem _ hq)
  have h := price_ramp i q D.mean hc hb hH hr
  have h₁ := le_abs_self (p * ((i:ℝ) - overlap (-r) r i))
  rw [abs_mul,hp] at h₁
  simp only [offer, shifted] at hm
  unfold rampValue
  dsimp only
  linarith only [h₁,h,hm]

omit [IsProbabilityMeasure P] [IsProbabilityMeasure ν] in
lemma ramp_center (hw : Gaussian.Walk ν d) (D : Age Ω) (r : ℕ) :
    (fun w => rampValue D r w 0) =ᵐ[P.prod ν] D.gain := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw.1] with w hw'
  simp only [rampValue, shift_zero, Age.gain, hw', sub_zero]

lemma ramp_int (hw : Gaussian.Walk ν d) (hc : D.Fit P)
    (hl : MemLp D.gain 2 (P.prod ν)) (r : ℕ) (p : ℝ) :
    Integrable (fun w => rampValue D r w p) (P.prod ν) := by
  have hi := (hl.integrable one_le_two).congr
    (ramp_center (P := P) hw D r).symm
  refine (hi.norm.add (integrable_const (|p| * (r:ℝ)))).mono'
    (ramp_meas hc r p).aestronglyMeasurable ?_
  filter_upwards [hc.good_pair ν] with w hn
  simp only [rampValue, shift_zero, Real.norm_eq_abs, Pi.add_apply]
  have h₁ := ramp_cap (r := r) hn w.2 p
  have h₂ := ramp_cap (r := r) hn (shifted r p w.2) (-p)
  rw [shift_add,add_neg_cancel,shift_zero,abs_neg] at h₂
  have h₃ := le_abs_self (D.top w.1 w.2 - D.mean)
  have h₄ := neg_le_abs (D.top w.1 w.2 - D.mean)
  exact abs_le.mpr ⟨by linarith only [h₂,h₄], by linarith only [h₁,h₃]⟩

/-- For a fixed output neither the direction nor its realized reward
is chosen using the Gaussian walk. Integrate the coordinate for the
given start first, then average over both clocks and the common coin. -/
lemma offer_mean (hw : Gaussian.Walk ν d) (hc : D.Fit P)
    (hl : MemLp D.gain 2 (P.prod ν)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {c H p : ℝ} (hc' : 0 < c) (hb : 0 < D.b) (hH : 0 < H)
    (hr : 4*H/c^2 * D.b^2 ≤ (r:ℝ)) (hp : |p| = H / D.b)
    {Z : Ω × ℝ → ℤ} {Q : Ω × ℝ → ℝ}
    (hq : ∀ᵐ w ∂P.prod μ, (Z w, Q w) ∈ D.offers w.1)
    (hz : Integrable (fun w => (Z w : ℝ)) (P.prod μ))
    (he : Integrable (fun w => price c (D.b) D.mean (Z w) (Q w)) (P.prod μ)) :
    p * (∫ w, (Z w:ℝ) ∂P.prod μ) -
      ((1+1/c)*D.b) * (∫ w, price c (D.b) D.mean (Z w) (Q w) ∂P.prod μ) ≤
      ∫ w, rampValue D r w p ∂P.prod ν := by
  have hi := ramp_int hw hc hl r p
  let G := fun ω => ∫ X, rampValue D r (ω,X) p ∂ν
  rw [integral_prod _ hi, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hz.const_mul p) (he.const_mul _)]
  have hG : (∫ w, G w.1 ∂P.prod μ) = ∫ ω, G ω ∂P := by
    rw [integral_fun_fst G,probReal_univ,one_smul]
  refine le_trans ?_ hG.le
  apply integral_mono_ae ((hz.const_mul p).sub (he.const_mul _)) (hi.integral_prod_left.comp_fst μ)
  filter_upwards [hq, Measure.quasiMeasurePreserving_fst.ae
    hc.good,
    Measure.quasiMeasurePreserving_fst.ae hi.prod_right_ae] with w hq' hn hi'
  obtain ⟨hiZ,hZ⟩ := Gaussian.walk_mean hw (Z w)
  let y := p * Z w - ((1+1/c)*D.b)*price c (D.b) D.mean (Z w) (Q w)
  have h := integral_mono (hiZ.add (integrable_const y)) hi'
    (ramp_offer hn hq' hc' hb hH hr hp)
  simp only [Pi.add_apply] at h
  rw [integral_add hiZ (integrable_const y), hZ, zero_add,
    integral_const, probReal_univ, one_smul] at h
  exact h

lemma sign_cost {v c C G H B z e p : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hb : 0 < B) (hh : H*v = G+1+(1+1/c)*C) (he : e ≤ C)
    (τ : Bool) (hz : v*B^2 ≤ (if τ then 1 else -1)*z)
    (hp : p = (if τ then 1 else -1) * (H/B)) :
    (G+1)*B ≤ p*z - ((1+1/c)*B)*e := by
  have h₁ := mul_le_mul_of_nonneg_left hz (show 0 ≤ H/B by positivity)
  rw [show H/B * (v*B^2) = (H*v)*B by field_simp, hh] at h₁
  have h₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ (1+1/c)*B by positivity)
  rw [hp]
  linarith only [h₁,h₂]

/-- Two starts in opposite directions, chosen before the walk, with a common auxiliary coordinate.
Their mean distance is at least v b², and the price of distance and lost reward is at most C. -/
def TwoWays (P : Measure Ω) (D : Age Ω) (v c C : ℝ) : Prop :=
  let U := P.prod (volume.restrict (Icc (0:ℝ) 1))
  ∃ (Z : Bool → Ω × ℝ → ℤ) (Q : Bool → Ω × ℝ → ℝ), ∀ τ,
    (∀ᵐ w ∂U, (Z τ w, Q τ w) ∈ D.offers w.1) ∧ Integrable (fun w => (Z τ w : ℝ)) U ∧
    v * D.b^2 ≤ (if τ then 1 else -1) * ∫ w, (Z τ w : ℝ) ∂U ∧
    Integrable (fun w => price c D.b D.mean (Z τ w) (Q τ w)) U ∧
    ∫ w, price c D.b D.mean (Z τ w) (Q τ w) ∂U ≤ C

/-- The slope, in units 1/b, at which the two starts win. -/
def leanAt (v c C G : ℝ) : ℝ := (G+1+(1+1/c)*C)/v

lemma competitors (hw : Gaussian.Walk ν d) (hc : D.Fit P) (hl : MemLp D.gain 2 (P.prod ν))
    (hb : 0 < D.b) {v c C G : ℝ} (hv : 0 < v) (hc' : 0 < c) (hC : 0 ≤ C) (hG : 0 ≤ G)
    (hg : (∫ w, D.gain w ∂P.prod ν) ≤ G*D.b) (ho : TwoWays P D v c C)
    (hr : 4*leanAt v c C G/c^2 * D.b^2 ≤ (r:ℝ)) :
    2*D.b ≤ ∫ w, changeAt D r (leanAt v c C G/D.b) w ∂P.prod ν := by
  let μ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  set H := leanAt v c C G with eH
  have hH : 0 < H := by rw [eH]; unfold leanAt; positivity
  have hh : H*v = G+1+(1+1/c)*C := div_mul_cancel₀ _ hv.ne'
  obtain ⟨Z,Q,hz⟩ := ho
  have claim (τ : Bool) :
      (G+1)*D.b ≤ ∫ w, rampValue D r w
        ((if τ then 1 else -1) * (H/D.b)) ∂P.prod ν := by
    obtain ⟨hq,hi,hm,hi',hm'⟩ := hz τ
    have hp : |(if τ then 1 else -1) * (H/D.b)| = H/D.b := by
      cases τ <;> simp [abs_of_pos (div_pos hH hb)]
    exact (sign_cost hc' hH hb hh hm' τ hm rfl).trans
      (offer_mean (μ := μ) (Z := Z τ) (Q := Q τ) hw hc hl hc' hb hH hr hp hq hi hi')
  have hi := ramp_int hw hc hl r
  have h₁ := claim true
  have h₂ := claim false
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at h₁ h₂
  unfold changeAt bend
  rw [integral_sub ((hi _).fun_add (hi _)) ((hi 0).const_mul _), integral_add (hi _) (hi _),
    integral_const_mul, integral_congr_ae (ramp_center (P := P) hw D r)]
  linarith only [hg,h₁,h₂]

/-- The lower constant. It depends on the variance only through the bounds lo and hi. -/
def lowConst (lo hi A H : ℝ) : ℝ :=
  1/(2*Real.exp ((Real.sqrt (4*H*(A+1)^2*hi)+2*(A+1)*H)*H/lo)*H^2)

/-- The lower bound for the response, with one constant for all variances in [lo, hi]. -/
theorem response_lower (hw : Gaussian.Walk ν d) (hc : D.Fit P) (hl : MemLp D.gain 2 (P.prod ν))
    (hB : 1 ≤ D.b) {lo hi A H : ℝ} (hlo : 0 < lo) (h₁ : lo ≤ d) (h₂ : (d:ℝ) ≤ hi) (hA : 0 < A)
    (hh : 0 < H) (he : ∀ r : ℕ, A * D.b^2 ≤ r →
      2*D.b ≤ ∫ w, changeAt D r (H/D.b) w ∂P.prod ν) :
    lowConst lo hi A H * D.b^3 ≤ D.response P ν := by
  have hp : 0 < (d:ℝ) := hlo.trans_le h₁
  have hhi := hp.trans_le h₂
  let J := Real.sqrt (4*H*(A+1)^2*hi)
  have hj : 0 < J := by unfold J; positivity
  have hj' : J^2 = 4*H*(A+1)^2*hi := Real.sq_sqrt (by positivity)
  have hb := zero_lt_one.trans_le hB
  let r := ⌈A * D.b^2⌉₊
  have hr : A * D.b^2 ≤ (r:ℝ) := Nat.le_ceil _
  have hr' : 0 < (r:ℝ) := lt_of_lt_of_le (by positivity) hr
  have ha : (r:ℝ) ≤ (A+1)*D.b^2 := by
    have hlt : (r:ℝ) < A * D.b^2 + 1 := Nat.ceil_lt_add_one (show 0 ≤ A * D.b^2 by positivity)
    linarith only [hlt, one_le_pow₀ hB (n := 2)]
  have k₁ : lowConst lo hi A H ≤ 1/(2*Real.exp ((J+2*(A+1)*H)*H/d)*H^2) := by
    unfold lowConst
    refine one_div_le_one_div_of_le (by positivity) ?_
    gcongr
  have k₂ := loss_scale hb hhi hh hr' ha hj'
  have k₃ : 4*(H/D.b)*(r:ℝ)^2*d ≤ D.b*(J*D.b)^2 :=
    (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans k₂
  exact (mul_le_mul_of_nonneg_right k₁ (by positivity)).trans
    ((exp_scale hb hp hh ha).trans (ramp_response (by exact_mod_cast hp) hw hc hl
      (by exact_mod_cast hr') (div_pos hh hb) (mul_pos hj hb) hb (he r hr) k₃))

end TetrominoDeposition.Mix.Respond
