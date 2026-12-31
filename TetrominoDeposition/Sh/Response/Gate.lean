/-
Le Chen. T:sh-order. The gate on the increment of the walk, and the mean second
difference at a slope of order 1/b(t). Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Response.Ramp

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

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0}
  {g : Ω × Profile ℝ → ℝ} {T h x : ℝ}

/-! ### The gate on the increment of the walk -/

def gated (g : Ω × Profile ℝ → ℝ) (r : ℕ) (T x p : ℝ) (w : Ω × Profile ℝ) : ℝ :=
  gate T (deltaWalk r w.2) * change g r p (move r x w)

def cut (P : Measure Ω) (ν : Gaussian.Law) (g : Ω × Profile ℝ → ℝ) (r : ℕ) (T x p : ℝ) : ℝ :=
  ∫ w, gated g r T x p w ∂P.prod ν

lemma gated_int (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g) (r : ℕ)
    (T x p : ℝ) : Integrable (gated g r T x p) (P.prod ν) := by
  have hm : Measurable (deltaWalk r) :=
    (measurable_pi_apply (r : ℤ)).sub (measurable_pi_apply (-(r : ℤ)))
  refine (change_int hN hρ hg r p x).mono'
    ((((gate_meas T).comp hm).comp measurable_snd).mul
      ((change_meas hg.meas r p).comp (move_meas r x))).aestronglyMeasurable ?_
  filter_upwards [good_first hN] with w hw
  have h := gate_mul T (deltaWalk r w.2) (change_bounds hρ hg (w := move r x w) hw r p).1
  unfold gated
  rw [Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

lemma cut_step (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hg : Reads ρ v N s g) (r : ℕ)
    (T x p : ℝ) :
    cut P ν g r T x (2 * p) =
      cut P ν g r T (x + p) p + 2 * cut P ν g r T x p + cut P ν g r T (x - p) p := by
  have hi (u : ℝ) := gated_int (ν := ν) hN hρ hg r T u p
  unfold cut
  rw [← integral_const_mul, ← integral_add (hi _) ((hi x).const_mul 2),
    ← integral_add ((hi _).fun_add ((hi x).const_mul 2)) (hi _)]
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [gated, change_double]
  ring

lemma change_mean (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d)
    (hg : Reads ρ v N s g) (hf : MemLp g 2 (P.prod ν)) (r : ℕ) (hp : 0 ≤ p) :
    (∫ w, change g r p w ∂P.prod ν) ≤ bend (slopeMean ρ v ν P N s) p := by
  obtain ⟨t, K, h, hk⟩ := radius hN hρ s
  have hq := tilt_int hρ hg (h.enlarge 0) (hk 0) hf
  have e (q : ℝ) : slopeMean ρ v ν P N s q = ∫ w, g (w.1, tilted q w.2) ∂P.prod ν := by
    unfold slopeMean
    rw [← integral_prod_swap]
    exact integral_congr_ae (tilt_ae hw hg (depth_and_good hN).2 q)
  unfold bend
  rw [e, e, e, ← integral_add (hq p) (hq (-p)), ← integral_const_mul,
    ← integral_sub ((hq p).fun_add (hq (-p))) ((hq 0).const_mul _)]
  exact integral_mono_ae (center_int hN hρ hg r p)
    (((hq p).fun_add (hq (-p))).sub ((hq 0).const_mul _))
    ((good_first hN).mono fun w hn => change_le hρ hg hn r hp)

lemma cut_upper (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hd : 0 < d)
    (hg : Reads ρ v N s g) (hf : MemLp g 2 (P.prod ν)) (hr : 0 < r) (hp : 0 < p)
    (hx : |x| ≤ h) :
    cut P ν g r T x p ≤
      Real.exp ((T + 2 * r * h) * h / d) * bend (slopeMean ρ v ν P N s) p := by
  have hj := gated_int (ν := ν) hN hρ hg r T x p
  have hi := center_int (ν := ν) hN hρ hg r p
  have ha := Real.exp_pos ((T + 2 * r * h) * h / d)
  apply le_trans _ (mul_le_mul_of_nonneg_left (change_mean hN hρ hw hg hf r hp.le) ha.le)
  unfold cut
  rw [integral_prod _ hj, integral_prod _ hi, ← integral_const_mul]
  apply integral_mono_ae hj.integral_prod_left (hi.integral_prod_left.const_mul _)
  filter_upwards [(depth_and_good hN).2] with ω hn
  exact gate_shift hd hw hr hx ((change_meas hg.meas r p).comp measurable_prodMk_left)
    fun X => change_bounds hρ hg (w := (ω, X)) hn r p

lemma cut_loss {B : ℝ} (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d)
    (hg : Reads ρ v N s g) (hh : 0 < h) (hT : 0 < T)
    (hb : 2 * B ≤ ∫ w, change g r h w ∂P.prod ν) (he : 4 * h * r ^ 2 * (d : ℝ) ≤ B * T ^ 2) :
    B ≤ cut P ν g r T 0 h := by
  have hk : Integrable (squareInc (Ω := Ω) r) (P.prod ν) := (delta_second hw r).1.comp_snd P
  have h₁ := (center_int (ν := ν) hN hρ hg r h).const_mul (T ^ 2)
  have h₂ := (gated_int (ν := ν) hN hρ hg r T 0 h).const_mul (T ^ 2)
  have h₃ := hk.const_mul (2 * h * r)
  have hm : (∫ w, T ^ 2 * change g r h w ∂P.prod ν) ≤
      ∫ w, T ^ 2 * gated g r T 0 h w + 2 * h * r * squareInc r w ∂P.prod ν := by
    apply integral_mono_ae h₁ (h₂.add h₃)
    filter_upwards [good_first hN] with w hn
    have hq := change_bounds hρ hg hn r h
    rw [abs_of_pos hh] at hq
    simpa only [gated, move, shift_zero, Prod.mk.eta, squareInc, Pi.add_apply]
      using gate_loss (z := deltaWalk r w.2) hT hq.1 hq.2
  rw [integral_add h₂ h₃, integral_const_mul, integral_const_mul, integral_const_mul,
    square_mean P hw] at hm
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hT)
  unfold cut
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg T), hm, he]

lemma ramp_response {B : ℝ} (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d)
    (hd : 0 < d) (hg : Reads ρ v N s g) (hr : 0 < r) (hh : 0 < h) (hT : 0 < T) (hB : 0 < B)
    (hb : 2 * B ≤ ∫ w, change g r h w ∂P.prod ν) (he : 4 * h * r ^ 2 * (d : ℝ) ≤ B * T ^ 2) :
    B / (2 * Real.exp ((T + 2 * r * h) * h / d) * h ^ 2) ≤ slabResponse ρ v ν P N s := by
  have hi := differentiable (ν := ν) hN hρ hw hd v s
  have hf := gain_L2 (ν := ν) hN hρ hw hg
  exact bend_detect hh hB (Real.exp_pos _) (hi.1.mono fun _ hx => hx.2) hi.2
    (cut_step hN hρ hg r T) (fun _ hp' _ hx => cut_upper hN hρ hw hd hg hf hr hp' hx)
    (cut_loss hN hρ hw hg hh hT hb he)

/-- The two directions make the mean second difference at the slope H/b(t) at least 2 b(t). -/
lemma competitors {b : ℝ → ℝ} {C c t₀ G H : ℝ} {t : ℕ} (hN : Clocks P N)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hg : Reads ρ v N (t : Time) g)
    (hc : 0 < c) (hH : 0 < H) (hh : H * c = G + 1 + (1 + 1 / c) * C) (hb : 0 < b t)
    (hG : (∫ w, g w ∂P.prod ν) ≤ G * b t) (hr : 4 * H / c ^ 2 * b t ^ 2 ≤ r) (ht : t₀ ≤ t)
    (hD : SlabDirections ρ v b C c t₀ P N) :
    2 * b t ≤ ∫ w, change g r (H / b t) w ∂P.prod ν := by
  have hf := gain_L2 (ν := ν) hN hρ hw hg
  obtain ⟨Z, Q, -, hq, hz⟩ := hD t ht
  have claim (τ : Bool) :
      (G + 1) * b t ≤ ∫ w, ramp g r w ((if τ then 1 else -1) * (H / b t)) ∂P.prod ν := by
    obtain ⟨hi, hm, hi', hm'⟩ := hz τ
    have hp : |(if τ then 1 else -1) * (H / b t)| = H / b t := by
      cases τ <;> simp [abs_of_pos (div_pos hH hb)]
    exact (sign_cost hc hH hb hh hm' τ hm rfl).trans
      (offer_mean hN hρ hw hg hf hc hb hH hr hp (hq.mono fun w h => h τ) hi hi')
  have hi := ramp_int hN hρ hg hf r
  have h₁ := claim true
  have h₂ := claim false
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, neg_one_mul] at h₁ h₂
  have h0 : (∫ w, ramp g r w 0 ∂P.prod ν) = ∫ w, g w ∂P.prod ν := by
    simp only [ramp, shift_zero, Prod.mk.eta]
  unfold change bend
  rw [integral_sub ((hi _).fun_add (hi _)) ((hi 0).const_mul _), integral_add (hi _) (hi _),
    integral_const_mul, h0]
  linarith only [hG, h₁, h₂]

lemma gain_mean {F B : ℝ} (hN : Clocks P N) (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d)
    (hg : Reads ρ v N s g) (hm : Moment (ν.prod P) (gainAt ρ v N s 0) 1 F B) :
    (∫ w, g w ∂P.prod ν) ≤ F * B := by
  obtain ⟨-, hi, hb⟩ := hm
  simp only [Real.rpow_one] at hi hb
  rw [← integral_prod_swap] at hb
  refine (integral_mono_ae ((gain_L2 hN hρ hw hg).integrable one_le_two) hi.swap ?_).trans hb
  filter_upwards [good_first hN] with w hn
  rw [show w = (w.1, w.2) from rfl, hg.eq _ _ hn]
  exact le_abs_self _

lemma lower_at {b : ℝ → ℝ} {C c t₀ G H A J : ℝ} {t : ℕ} (hN : Clocks P N)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hw : Gaussian.Walk ν d) (hd : 0 < d) (hc : 0 < c) (hH : 0 < H)
    (hh : H * c = G + 1 + (1 + 1 / c) * C) (hA : A = 4 * H / c ^ 2) (hJ : 0 < J)
    (hj : J ^ 2 = 4 * H * (A + 1) ^ 2 * d) (hb : 1 ≤ b t)
    (hm : Moment (ν.prod P) (gainAt ρ v N t 0) 1 G (b t)) (ht : t₀ ≤ t)
    (hD : SlabDirections ρ v b C c t₀ P N) :
    1 / (2 * Real.exp ((J + 2 * (A + 1) * H) * H / d) * H ^ 2) * b t ^ 3 ≤
      slabResponse ρ v ν P N t := by
  have hB := zero_lt_one.trans_le hb
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hA' : 0 < A := by rw [hA]; positivity
  obtain ⟨g, hg⟩ := exists_reads hN hρ v (t : Time)
  obtain ⟨r, hr, ha⟩ : ∃ r : ℕ, A * b t ^ 2 ≤ r ∧ (r : ℝ) ≤ (A + 1) * b t ^ 2 := by
    refine ⟨⌈A * b t ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have hlt := Nat.ceil_lt_add_one (show 0 ≤ A * b t ^ 2 by positivity)
    linarith only [hlt, one_le_pow₀ hb (n := 2)]
  have hr' : 0 < (r : ℝ) := lt_of_lt_of_le (by positivity) hr
  have hk := competitors hN hρ hw hg hc hH hh hB (gain_mean hN hρ hw hg hm) (hA ▸ hr) ht hD
  exact (exp_scale hB hp hH ha).trans (ramp_response hN hρ hw hd hg (by exact_mod_cast hr')
    (div_pos hH hB) (mul_pos hJ hB) hB hk (loss_scale hB hp hH hr' ha hj))

lemma constants {C c G D : ℝ} (hC : 0 < C) (hc : 0 < c) (hG : 0 < G) (hD : 0 < D) :
    ∃ H A J : ℝ, 0 < H ∧ H * c = G + 1 + (1 + 1 / c) * C ∧ A = 4 * H / c ^ 2 ∧ 0 < A ∧ 0 < J ∧
      J ^ 2 = 4 * H * (A + 1) ^ 2 * D := by
  have hH : 0 < (G + 1 + (1 + 1 / c) * C) / c := by positivity
  refine ⟨_, _, Real.sqrt _, hH, div_mul_cancel₀ _ hc.ne', rfl, by positivity,
    Real.sqrt_pos.mpr (by positivity), Real.sq_sqrt (by positivity)⟩

end Response
end TetrominoDeposition.Sh
