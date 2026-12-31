/- Le Chen. Square M1, P:sh-mixed. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorFlatMixedTarget
public import TetrominoDeposition.Gaussian.FlatMixed.Scales
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal Topology

namespace TetrominoDeposition.Sh.FlatComparison
open Graphical Shells Gaussian
open Shells.Variables (Scales)
universe u

open FlatProof
variable {g b : ℝ → ℝ} {S : Scales}

lemma match_scale (h : AnchorInverse g b) (hp : S.Physical g) {s : ℝ} (hs : 0 < s) :
    S.B s = b s := (h.1 s hs).2.2 _ (hp.pos _ hs) (hp.inverse _ hs)

/-- Invert the root at √m by continuity, before rounding any time. -/
lemma actual (h : AnchorInverse g b) :
    ∀ᶠ m : ℕ in atTop, 1 ≤ duration g m ∧ b (duration g m) ^ 2 = m := by
  have hl : Tendsto (fun m : ℕ => √(m : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop (b 1)] with m hm
  obtain ⟨u,hu,hu'⟩ := ((eventually_ge_atTop (1:ℝ)).and
    (h.2.2.2.1.eventually_ge_atTop (√(m:ℝ)))).exists
  have hc : ContinuousOn b (Icc 1 u) := h.2.1.mono fun _ ht => zero_lt_one.trans_le ht.1
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc hu hc
    (show √(m:ℝ) ∈ Icc (b 1) (b u) from ⟨hm,hu'⟩)
  have pos := zero_lt_one.trans_le hs.1
  obtain ⟨hb,eq,_⟩ := h.1 s pos
  have hd : duration g m = s := by
    unfold duration
    rw [← he, div_eq_iff (right_ne_zero_of_mul (eq.trans_ne hb.ne'))]
    exact eq.symm
  rw [hd,he,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact ⟨hs.1,rfl⟩

lemma large (h : AnchorInverse g b) : Tendsto (fun m => ⌈duration g m⌉₊) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  filter_upwards [actual h,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_gt_atTop
    (b ((k:ℝ)+1)^2)] with m hm hlarge
  by_contra! hlt
  have hs := (Nat.le_ceil (duration g m)).trans
    (show (⌈duration g m⌉₊:ℝ) ≤ (k:ℝ)+1 by
      have h' : (⌈duration g m⌉₊:ℝ) < (k:ℝ) := by exact_mod_cast hlt
      linarith)
  have hpos := zero_lt_one.trans_le hm.1
  have hh := h.2.2.1.monotoneOn hpos (hpos.trans_le hs) hs
  have hle := pow_le_pow_left₀ (h.1 _ hpos).1.le hh 2
  exact (not_lt_of_ge (hm.2.symm.le.trans hle)) hlarge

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

lemma schedule (h : AnchorInverse g b) (hp : S.Physical g) :
    ∀ᶠ m : ℕ in atTop, let s := duration g m
      let n := ⌈s⌉₊
      1 ≤ s ∧ b s ^ 2 = m ∧ (m : ℝ) ≤ S.W n ∧ S.W n ≤ 2*m ∧ 2*m ≤ n := by
  filter_upwards [actual h,(large h).eventually (small_width hp)] with m hm hw
  intro s n
  have hs : 0 < s := zero_lt_one.trans_le hm.1
  have hsn : s ≤ (n:ℝ) := Nat.le_ceil s
  have hn := hs.trans_le hsn
  have hw' : S.W n = b n ^ 2 := by change S.B n ^ 2 = _; rw [match_scale h hp hn]
  have hm' : b s ^ 2 = m := hm.2
  have hlo : (m : ℝ) ≤ S.W n := by
    rw [hw',← hm']
    exact pow_le_pow_left₀ (h.1 _ hs).1.le (h.2.2.1.monotoneOn hs hn hsn) _
  refine ⟨hm.1,hm.2,hlo,?_,?_⟩
  · have hr := h.2.2.2.2 hs hn hsn
    have hle := (div_le_div_iff₀ hn hs).mp hr
    rw [hw']
    have hns : (n : ℝ) ≤ 2*s := by linarith [Nat.ceil_lt_add_one hs.le,show 1 ≤ s from hm.1]
    apply le_of_mul_le_mul_right _ hs
    rw [hm'] at hle
    nlinarith [mul_le_mul_of_nonneg_left hns (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  · have he := (mul_le_mul_of_nonneg_left hlo (by norm_num : (0:ℝ) ≤ 2)).trans hw
    exact_mod_cast he

end TetrominoDeposition.Sh.FlatComparison
