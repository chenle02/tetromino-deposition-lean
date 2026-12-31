/-
Le Chen. T:sh-order, I4b, following SQ1 Q5d part (a). Record times of the flat deviation
and the hit list along them. Book, Chapter 20. Adapted: Ages/GapHitsFirst.lean
(gap_hits_envelope), Ages/GapHitsGrowth.lean (gap_hits_log, gap_hits_growth),
Ages/GapHits.lean (gap_hits_step, gap_hits) and Ages/GapHitPower.lean (the hit list in
hit_power). Here L is one function, the growth comes from Lower and the slope order from
Upright.Scale.Ratios. Adapted from Sh/Decay/HitsRecords.lean for the upright bar (move reward
3/4).
-/
module

public import TetrominoDeposition.Sh.UprightSecants.Decay.PartsTarget
public import TetrominoDeposition.Sh.UprightSecants.Decay.HitsTools
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter Set

namespace TetrominoDeposition.Sh.UprightSecants.Decay

open Graphical

/-- (1 + L_r) / r^(1/8), the quantity whose first level times are the hits. -/
def recordRatio (L : Time → ℝ) (r : Time) : ℝ := (1 + L r) / (r : ℝ) ^ (1 / 8 : ℝ)

lemma one_le_coe {r : Time} (hr : 1 ≤ r) : (1 : ℝ) ≤ r := by exact_mod_cast hr

lemma rpow_eighth_pos {r : Time} (hr : 1 ≤ r) : 0 < (r : ℝ) ^ (1 / 8 : ℝ) :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_coe hr)) _

/-- A record of the ratio is a time where the envelope is 1 + L. -/
lemma record_envelope {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ}
    (hE : Upright.Scale.Envelope g L B h cap) {T : Time} (hT : 1 ≤ T)
    (hle : ∀ r ∈ Icc 1 T, recordRatio L r ≤ recordRatio L T) : B T = 1 + L T := by
  have hT' := one_le_coe hT
  have hTp := rpow_eighth_pos hT
  have hG : IsGreatest
      ((fun r : Time => (1 + L r) * ((T : ℝ) / r) ^ (1 / 8 : ℝ)) '' Icc 1 T) (1 + L T) := by
    refine ⟨⟨T, ⟨hT, le_rfl⟩, ?_⟩, ?_⟩
    · simp only
      rw [div_self (by positivity : (T : ℝ) ≠ 0), Real.one_rpow, mul_one]
    · rintro _ ⟨r, hr, rfl⟩
      have hrp := rpow_eighth_pos hr.1
      have h1 := hle r hr
      unfold recordRatio at h1
      rw [div_le_div_iff₀ hrp hTp] at h1
      change (1 + L r) * ((T : ℝ) / r) ^ (1 / 8 : ℝ) ≤ 1 + L T
      rw [Real.div_rpow (by positivity) (by positivity), ← mul_div_assoc, div_le_iff₀ hrp]
      exact h1
  exact (hE T hT).2.2.1.unique hG.isLUB

/-- The lower deviation bound beats t^(1/16) t^(1/8) eventually. -/
lemma low_growth {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop,
      t ^ (1 / 16 : ℝ) * t ^ (1 / 8 : ℝ) ≤ c * (t / Real.log (2 + t)) ^ (1 / 4 : ℝ) := by
  have he := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 4)).bound
    (by positivity : 0 < c ^ 4 / 2)
  filter_upwards [he, eventually_ge_atTop (2:ℝ)] with t h ht
  have ht0 : 0 < t := zero_lt_two.trans_le ht
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
    Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)] at h
  have hle : 2 + t ≤ t ^ 2 := by nlinarith
  have hlog := Real.log_le_log (by positivity) hle
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  have hl0 : 0 < Real.log (2 + t) := Real.log_pos (by linarith)
  have key : Real.log (2 + t) ≤ c ^ 4 * t ^ (1 / 4 : ℝ) := by linarith
  have e1 : t ^ (1 / 16 : ℝ) * t ^ (1 / 8 : ℝ) = (t ^ (3 / 4 : ℝ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add ht0, ← Real.rpow_mul ht0.le]
    norm_num
  have e2 : c * (t / Real.log (2 + t)) ^ (1 / 4 : ℝ) =
      (c ^ 4 * (t / Real.log (2 + t))) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num, Real.pow_rpow_inv_natCast hc.le (by norm_num)]
  rw [e1, e2]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rw [mul_div_assoc', le_div_iff₀ hl0]
  calc t ^ (3 / 4 : ℝ) * Real.log (2 + t)
      ≤ t ^ (3 / 4 : ℝ) * (c ^ 4 * t ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = c ^ 4 * t := by
        rw [mul_left_comm, ← Real.rpow_add ht0]
        norm_num

/-- Levels l R^i are reached by time M^(i+1). -/
lemma record_growth {L : Time → ℝ} {c : ℝ} (hc : 0 < c)
    (hlow : ∀ T : Time, 1 ≤ T →
      c * ((T : ℝ) / Real.log (2 + T)) ^ (1 / 4 : ℝ) ≤ 1 + L T)
    {l R : ℝ} (hl : 0 < l) (hR : 1 ≤ R) :
    ∃ M : Time, 1 < M ∧ ∀ i : ℕ, l * R ^ i ≤ recordRatio L (M ^ (i + 1)) := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp (low_growth hc)
  have hex : ∀ᶠ M : ℝ in atTop, 1 < M ∧ m ≤ M ∧ max l R ≤ M ^ (1 / 16 : ℝ) :=
    (eventually_gt_atTop _).and ((eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 16)).eventually (eventually_ge_atTop _)))
  obtain ⟨M, hM, h0, h1⟩ := hex.exists
  have hM0 : (0:ℝ) ≤ M := by linarith
  refine ⟨M.toNNReal, ?_, fun i => ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hM0, NNReal.coe_one]
    exact hM
  have hc' : ((M.toNNReal ^ (i + 1) : Time) : ℝ) = M ^ (i + 1) := by
    rw [NNReal.coe_pow, Real.coe_toNNReal _ hM0]
  have hMt : M ≤ M ^ (i + 1) := le_self_pow₀ hM.le (Nat.succ_ne_zero i)
  have ht1 : (1 : Time) ≤ M.toNNReal ^ (i + 1) := by
    rw [← NNReal.coe_le_coe, hc', NNReal.coe_one]
    linarith
  have htp : 0 < ((M.toNNReal ^ (i + 1) : Time) : ℝ) := by
    rw [hc']
    positivity
  have hg := hm ((M.toNNReal ^ (i + 1) : Time) : ℝ) (by rw [hc']; linarith)
  have hlow' := hlow _ ht1
  have hle : l * R ^ i ≤ ((M.toNNReal ^ (i + 1) : Time) : ℝ) ^ (1 / 16 : ℝ) := by
    rw [hc', ← Real.rpow_pow_comm hM0, pow_succ']
    obtain ⟨h3, h4⟩ := max_le_iff.mp h1
    exact mul_le_mul h3 (pow_le_pow_left₀ (by linarith) h4 i) (pow_nonneg (by linarith) _)
      (hl.le.trans h3)
  unfold recordRatio
  rw [le_div_iff₀ (Real.rpow_pos_of_pos htp _)]
  exact (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg htp.le _)).trans (hg.trans hlow')

/-- The slope ratio over a later age is at most max 1 C. -/
lemma ratio_slope {g : ℝ → ℝ} {L B h : Time → ℝ} {cap C c ζ : ℝ}
    (hE : Upright.Scale.Envelope g L B h cap) (hR : Upright.Scale.Ratios B h C c ζ) (hζ : 0 < ζ)
    {s t : Time} (hs : 1 ≤ s) (hst : s ≤ t) : h t ≤ max 1 C * h s := by
  have ht := hs.trans hst
  have hq := hR s t hs hst
  dsimp only at hq
  have hs' := one_le_coe hs
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have hsp : (0:ℝ) < s := by linarith
  have htp : (0:ℝ) < t := by linarith
  have hBs := zero_lt_one.trans_le (hE s hs).1
  have hBt := zero_lt_one.trans_le (hE t ht).1
  have hhs := (hE s hs).2.1
  have hr1 : (1:ℝ) ≤ t / s := (one_le_div hsp).mpr hst'
  have hpow : (t / s : ℝ) ^ (1 - ζ) ≤ t / s := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hr1 (show 1 - ζ ≤ 1 by linarith)
  have hC0 : 0 ≤ C := by
    have := hq.2.1
    by_contra! hC
    have : C * (t / s : ℝ) ^ (1 - ζ) < 0 :=
      mul_neg_of_neg_of_pos hC (Real.rpow_pos_of_pos (by positivity) _)
    linarith [div_pos hBt hBs]
  have hBB : B t / B s ≤ C * (t / s) := hq.2.1.trans (mul_le_mul_of_nonneg_left hpow hC0)
  have hd : (B t / t) / (B s / s) ≤ C := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hBs] at hBB
    rw [div_le_iff₀ htp]
    calc B t ≤ C * (t / s) * B s := hBB
      _ = C * (B s / s) * t := by field_simp
  have h6 := hq.2.2.2.2.2
  rw [div_le_iff₀ hhs] at h6
  exact h6.trans (mul_le_mul_of_nonneg_right (max_le_max le_rfl hd) hhs.le)

/-- Over a ratio of ages at least max 1 C^(1/ζ) the slope does not increase. -/
lemma ratio_anti {g : ℝ → ℝ} {L B h : Time → ℝ} {cap C c ζ : ℝ}
    (hE : Upright.Scale.Envelope g L B h cap) (hR : Upright.Scale.Ratios B h C c ζ) (hζ : 0 < ζ)
    (hC : 0 < C) {s t : Time} (hs : 1 ≤ s) (hst : s ≤ t)
    (hA : max 1 (C ^ (1 / ζ)) ≤ (t : ℝ) / s) : h t ≤ h s := by
  have ht := hs.trans hst
  have hq := hR s t hs hst
  dsimp only at hq
  have hs' := one_le_coe hs
  have hsp : (0:ℝ) < s := by linarith
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have htp : (0:ℝ) < t := by linarith
  have hBs := zero_lt_one.trans_le (hE s hs).1
  have hBt := zero_lt_one.trans_le (hE t ht).1
  have hhs := (hE s hs).2.1
  set r : ℝ := t / s with hr
  have hr0 : 0 < r := div_pos htp hsp
  have hrz : C ≤ r ^ ζ := by
    have h1 : C ^ (1 / ζ) ≤ r := (le_max_right _ _).trans hA
    have h2 := Real.rpow_le_rpow (by positivity) h1 hζ.le
    rwa [one_div, Real.rpow_inv_rpow hC.le hζ.ne'] at h2
  have hpow : C * r ^ (1 - ζ) ≤ r := by
    rw [Real.rpow_sub hr0, Real.rpow_one, mul_div_assoc', div_le_iff₀ (by positivity)]
    rw [mul_comm C r]
    exact mul_le_mul_of_nonneg_left hrz hr0.le
  have hBB : B t / B s ≤ r := hq.2.1.trans hpow
  have hd : (B t / t) / (B s / s) ≤ 1 := by
    rw [div_le_one (by positivity), div_le_iff₀ htp]
    rw [div_le_iff₀ hBs, hr] at hBB
    calc B t ≤ t / s * B s := hBB
      _ = B s / s * t := by ring
  have h6 := hq.2.2.2.2.2
  rw [max_eq_left hd, div_le_one hhs] at h6
  exact h6

end TetrominoDeposition.Sh.UprightSecants.Decay
