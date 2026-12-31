/-
Le Chen. T:sh-order, I15a. The inverse duration and rounded width. Book, Chapter 20.
Adapted from Sh/FlatComparison/Scale.lean (SQ2 M1).
-/
module

public import TetrominoDeposition.Sh.UprightFlatMixedTarget
public import TetrominoDeposition.Gaussian.FlatMixed.Scales
public import TetrominoDeposition.Shells.Variables.SpeedRatioClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.FlatSubtraction

open Graphical Gaussian.FlatProof
open Shells.Variables (Scales)

universe u

variable {g : ℝ → ℝ} {S : Scales}

/-- The physical scale reaches √m above any prescribed threshold.
The inverse equation determines the time at that width. -/
lemma actual (hp : S.Physical g) {r : ℝ} (hr : S.t₀ ≤ r) :
    ∀ᶠ m : ℕ in atTop, r ≤ duration g m ∧ S.W (duration g m) = m := by
  have hl : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop (S.B r)] with m hm
  obtain ⟨s,hs,he⟩ := Shells.Variables.exists_scale hp hr hm
  have pos := zero_lt_one.trans_le ((hp.t₀_ge.trans hr).trans hs)
  have eq := hp.inverse s pos
  have hd : duration g m = s := by
    unfold duration
    rw [← he, div_eq_iff (right_ne_zero_of_mul (eq.trans_ne (hp.pos s pos).ne'))]
    exact eq.symm
  rw [hd]
  refine ⟨hs, ?_⟩
  change S.B s ^ 2 = _
  rw [he, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma large (hp : S.Physical g) : Tendsto (fun m => ⌈duration g m⌉₊) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [actual hp (le_max_left S.t₀ (k:ℝ))] with m hm
  exact Nat.cast_le (α := ℝ) |>.mp (((le_max_right _ _).trans hm.1).trans (Nat.le_ceil _))

lemma small_width (hp : S.Physical g) :
    ∀ᶠ n : ℕ in atTop, 2 * S.W n ≤ (n : ℝ) := by
  let U := (S.B S.t₀ * S.R)^2 / (S.t₀ ^ (2 * S.b))
  have ht : Tendsto (fun n : ℕ => U * (n:ℝ)^(-(1 - 2*S.b))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=U)).mul
      ((tendsto_rpow_neg_atTop (show 0 < 1 - 2*S.b by linarith [hp.b_lt])).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop S.t₀] with n hn hs
  have h₀ := zero_lt_one.trans_le hp.t₀_ge
  have hn₀ := h₀.trans_le hs
  have hw : S.W n ≤ U * (n:ℝ)^(2*S.b) := (W_power_bounds hp le_rfl h₀ hs).2
  have he : U * (n:ℝ)^(-(1 - 2*S.b)) * n = U * (n:ℝ)^(2*S.b) := by
    rw [mul_assoc,← Real.rpow_add_one hn₀.ne']
    ring_nf
  have hle := mul_le_mul_of_nonneg_right hn.le hn₀.le
  linarith only [hw,he,hle]

/-- Keep the power bounds at the rounded duration and the exact width
at the real duration. The last inequality is used for the ordered lists. -/
lemma schedule (hp : S.Physical g) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ m : ℕ in atTop,
      let s := duration g m
      let n := ⌈s⌉₊
      S.t₀ ≤ s ∧ S.W s = m ∧ (m : ℝ) ≤ S.W n ∧ S.W n ≤ 2*m ∧
        c * (n : ℝ) ^ (2 * S.a) ≤ m ∧ (m : ℝ) ≤ C * (n : ℝ) ^ (2 * S.b) ∧
        2*m ≤ n := by
  let L := (S.B S.t₀ / S.R)^2 / S.t₀ ^ (2*S.a)
  let U := (S.B S.t₀ * S.R)^2 / S.t₀ ^ (2*S.b)
  have ht₀ := zero_lt_one.trans_le hp.t₀_ge
  have hb₀ := hp.pos _ ht₀
  have hr := zero_lt_one.trans_le hp.R_ge
  refine ⟨L/2,U,by unfold L; positivity,by unfold U; positivity,?_⟩
  filter_upwards [actual hp le_rfl, (large hp).eventually (small_width hp)] with m hm hw
  intro s n
  have hs : 0 < s := ht₀.trans_le hm.1
  have hsn : s ≤ (n:ℝ) := Nat.le_ceil s
  have hn := hs.trans_le hsn
  have hm' : S.B s ^ 2 = m := hm.2
  have hlo : (m : ℝ) ≤ S.W n := by
    rw [← hm']
    exact pow_le_pow_left₀ (hp.pos _ hs).le (hp.mono hs hn hsn) 2
  have hhi : S.W n ≤ 2*m := by
    have hns : (n : ℝ) ≤ 2*s := by
      linarith [show (n:ℝ) < s + 1 from Nat.ceil_lt_add_one hs.le, hp.t₀_ge.trans hm.1]
    have hb := hp.pos _ hs
    have hb' := hp.pos _ hn
    have hh := pow_le_pow_left₀ (div_nonneg hb'.le hb.le) (hp.ratios s n hm.1 hsn).2.2 2
    rw [div_pow, Real.sq_sqrt (div_nonneg hn.le hs.le), div_le_iff₀ (by positivity), hm'] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hns) (Nat.cast_nonneg _))
  have hpow : L * (n:ℝ)^(2*S.a) ≤ S.W n ∧ S.W n ≤ U * (n:ℝ)^(2*S.b) :=
    W_power_bounds hp le_rfl ht₀ (hm.1.trans hsn)
  refine ⟨hm.1,hm.2,hlo,hhi,?_,hlo.trans hpow.2,?_⟩
  · linarith only [hpow.1,hhi]
  · have he : (2:ℝ) * m ≤ n := (mul_le_mul_of_nonneg_left hlo (by norm_num)).trans hw
    exact_mod_cast he

end TetrominoDeposition.Sh.Upright.FlatSubtraction
