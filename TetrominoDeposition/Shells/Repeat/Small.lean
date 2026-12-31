/-
Le Chen. Proof. The errors of P:tt-cost on pieces of length of order b(s) are o(b(s)), and
the error on the whole slab is o(s). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.ScaleRatios
public import TetrominoDeposition.Shells.Intervals.Errors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Filter Topology Asymptotics

namespace TetrominoDeposition.Shells.Repeat

open Variables (Scales)

variable {S : Scales} {w : ℝ → ℝ}

/-- b(s) is at least a multiple of s^a. -/
lemma height_lower (h : S.Physical w) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, S.t₀ ≤ s → c*s^S.a ≤ S.B s := by
  have h0 := h.t₀_pos
  have hB := h.pos _ h0
  have hR : 0 < S.R := zero_lt_one.trans_le h.R_ge
  refine ⟨S.B S.t₀/(S.R*S.t₀^S.a), by positivity, fun s hs => ?_⟩
  have h1 := (le_div_iff₀ hB).1 (h.ratios _ _ le_rfl hs).1
  rw [Real.div_rpow (h0.le.trans hs) h0.le] at h1
  refine le_trans (le_of_eq ?_) h1
  field_simp

lemma height_upper (h : S.Physical w) :
    ∃ c : ℝ, 0 < c ∧ ∀ s, S.t₀ ≤ s → S.B s ≤ c*s^S.b := by
  have h0 := h.t₀_pos
  have hB := h.pos _ h0
  have hR : 0 < S.R := zero_lt_one.trans_le h.R_ge
  refine ⟨S.R*S.B S.t₀/S.t₀^S.b, by positivity, fun s hs => ?_⟩
  have h1 := (div_le_iff₀ hB).1 (h.ratios _ _ le_rfl hs).2.1
  rw [Real.div_rpow (h0.le.trans hs) h0.le] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp

lemma height_atTop (h : S.Physical w) : Tendsto S.B atTop atTop := by
  obtain ⟨c, hc, hl⟩ := height_lower h
  refine tendsto_atTop_mono' _ ?_ ((tendsto_rpow_atTop h.a_pos).const_mul_atTop hc)
  filter_upwards [eventually_ge_atTop S.t₀] with s hs using hl s hs

/-- The logarithmic size of the problem on a window of radius Ms. -/
def logs (S : Scales) (u M s : ℝ) : ℝ := u + Real.log (2+s) + Real.log (2 + M*s/S.errW s)

lemma logs_power (h : S.Physical w) {u M r : ℝ} (hu : 1 ≤ u) (hM : 0 ≤ M) (hr : 0 < r) (k : ℕ) :
    ∃ E : ℝ, 0 < E ∧ ∀ s, S.t₀ ≤ s → 0 ≤ logs S u M s ∧ logs S u M s ^ k ≤ E*s^r := by
  have h0 := h.t₀_pos
  have hW := h.W_pos h0
  set c := 1 + M/S.W S.t₀ with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  obtain ⟨E, hE, hlog⟩ := Intervals.log_power hr (zero_le_one.trans hc1) k
  refine ⟨(u+2)^k*E, by positivity, fun s hs => ?_⟩
  have hs0 := h0.trans_le hs
  have e : S.errW s = S.W s := by rw [Scales.errW, max_eq_right hs]
  have hW' : S.W S.t₀ ≤ S.W s := h.W_mono h0 hs
  have hWs := hW.trans_le hW'
  have a1 : M*s/S.W s ≤ c*s := by
    have : M*s/S.W s ≤ M*s/S.W S.t₀ := div_le_div_of_nonneg_left (by positivity) hW hW'
    refine this.trans ?_
    rw [hc, add_mul, one_mul, div_mul_eq_mul_div]; linarith
  have a2 : 0 ≤ M*s/S.W s := by positivity
  have l0 := Intervals.log_nonneg (show 0 ≤ c*s by positivity)
  have l1 := Intervals.log_nonneg hs0.le
  have l2 := Intervals.log_nonneg a2
  have l3 : Real.log (2+s) ≤ Real.log (2+c*s) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have l4 : Real.log (2+M*s/S.W s) ≤ Real.log (2+c*s) :=
    Real.log_le_log (by linarith) (by linarith)
  have p0 : 0 ≤ logs S u M s := by rw [logs, e]; linarith
  refine ⟨p0, ?_⟩
  have p1 : logs S u M s ≤ (u+2)*(1 + Real.log (2+c*s)) := by
    rw [logs, e]; nlinarith
  calc _ ≤ ((u+2)*(1 + Real.log (2+c*s)))^k := pow_le_pow_left₀ p0 p1 k
    _ = (u+2)^k*(1 + Real.log (2+c*s))^k := mul_pow _ _ _
    _ ≤ (u+2)^k*(E*s^r) :=
      mul_le_mul_of_nonneg_left (hlog s (h.t₀_ge.trans hs)) (by positivity)
    _ = _ := by ring

lemma power_small {f : ℝ → ℝ} (hf : Tendsto f atTop atTop) {p G ρ : ℝ} (hp : p < 1)
    (hρ : 0 < ρ) : ∀ᶠ s in atTop, G*f s^p ≤ ρ*f s := by
  have h1 : Tendsto (fun s => G*f s^(-(1-p))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (sub_pos.2 hp)).comp hf).const_mul G
  filter_upwards [h1.eventually (gt_mem_nhds hρ), hf.eventually_gt_atTop 0] with s hs h0
  have e : f s^p = f s^(-(1-p))*f s := by
    nth_rw 3 [← Real.rpow_one (f s)]
    rw [← Real.rpow_add h0]; ring_nf
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs.le h0.le

/-- All smallness conditions on the scale s used in the proof. -/
theorem small (h : S.Physical w) {u M C G l ρ : ℝ} (hu : 1 ≤ u) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hl : 0 < l) (hρ : 0 < ρ) (k : ℕ) : ∀ᶠ s in atTop,
      C*logs S u M s^k ≤ ρ*S.B s ∧ C*S.errB (l*S.B s+1)*logs S u M s^k + G ≤ ρ*S.B s ∧
      C*S.errB s*logs S u M s^k ≤ ρ*s ∧ l*S.B s+2 ≤ s := by
  have h0 := h.t₀_pos
  have ha := h.a_pos
  have hb : 0 < S.b := ha.trans h.ab
  have hb1 := h.b_lt
  obtain ⟨c, hc, low⟩ := height_lower h
  obtain ⟨c', hc', up⟩ := height_upper h
  set r := S.a*((1-S.b)/2) with hr
  have hr0 : 0 < r := mul_pos ha (by linarith)
  have hr1 : r ≤ S.a := mul_le_of_le_one_right ha.le (by linarith)
  obtain ⟨E, hE, hlog⟩ := logs_power h hu hM hr0 k
  have hB := height_atTop h
  set E' := E*(1/c)^((1-S.b)/2) with hE'
  have hE0 : 0 < E' := by positivity
  -- the logarithms against a power of b(s)
  have key : ∀ s, S.t₀ ≤ s → logs S u M s^k ≤ E'*S.B s^((1-S.b)/2) := by
    intro s hs
    have hs0 := h0.trans_le hs
    have h1 : s^S.a ≤ 1/c*S.B s := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith [low s hs]
    refine (hlog s hs).2.trans ?_
    rw [hr, Real.rpow_mul hs0.le, hE', mul_assoc,
      ← Real.mul_rpow (by positivity) (h.pos s hs0).le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) h1 (by linarith)) hE.le
  filter_upwards [eventually_ge_atTop S.t₀,
    power_small hB (p := (1-S.b)/2) (G := C*E') (by linarith) hρ,
    power_small hB (p := S.b+(1-S.b)/2) (G := C*(c'*(l+1+S.t₀)^S.b)*E')
      (by linarith) (half_pos hρ),
    hB.eventually_ge_atTop 1, hB.eventually_ge_atTop (2*G/ρ),
    power_small tendsto_id (p := S.b+r) (G := C*c'*E) (by linarith [h.ab]) hρ,
    power_small tendsto_id (p := S.b) (G := l*c') (by linarith) (half_pos one_pos),
    eventually_ge_atTop (4:ℝ)] with s hs s1 s2 s3 s4 s5 s6 s7
  have hs0 := h0.trans_le hs
  have k0 := key s hs
  have kp := pow_nonneg (hlog s hs).1 k
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left k0 hC).trans (by rw [← mul_assoc]; exact s1)
  · have a1 : max S.t₀ (l*S.B s+1) ≤ (l+1+S.t₀)*S.B s := by
      refine max_le ?_ ?_ <;> nlinarith
    have a2 : S.errB (l*S.B s+1) ≤ c'*(l+1+S.t₀)^S.b*S.B s^S.b := by
      refine (up _ (le_max_left _ _)).trans ?_
      rw [mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (h0.le.trans (le_max_left _ _)) a1 hb.le) hc'.le
    have a3 : C*S.errB (l*S.B s+1)*logs S u M s^k ≤ ρ/2*S.B s := by
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left a2 hC) k0 kp (by positivity)) ?_
      refine le_of_eq_of_le ?_ s2
      rw [Real.rpow_add (by linarith)]; ring
    have a4 : G ≤ ρ/2*S.B s := by
      rw [div_le_iff₀ hρ] at s4; linarith
    linarith
  · have e : S.errB s = S.B s := by rw [Scales.errB, max_eq_right hs]
    rw [e]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (up s hs) hC)
      (hlog s hs).2 kp (by positivity)) (le_of_eq_of_le ?_ s5)
    simp only [id]
    rw [Real.rpow_add hs0]; ring
  · have := mul_le_mul_of_nonneg_left (up s hs) hl.le
    simp only [id] at s6
    linarith

end TetrominoDeposition.Shells.Repeat
