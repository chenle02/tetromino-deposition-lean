/- Le Chen. D1–D3, IV.1. The square one-duration connection. Adapted from Shells.GainConnect. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Pay
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Shells.ForceRange
public import TetrominoDeposition.Shells.Interior.ExitScale
public import TetrominoDeposition.Shells.Diameter.Panels

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)
open Variables (Scales Shape)

open Interior (allowance)
open ForceRange (far far_one)

variable {S : Scales} {F : Shape} {v : ℝ → ℝ} {B₀ : ℝ}

/-- All pairs within A W_T of y are connected in duration T at cost at most G b(T). -/
theorem connect (f : S.Physical v) (g : F.Valid S v B₀) {ε C u : ℝ} (hε : 0 ≤ ε)
    (hC : 1 ≤ C) (hu : 1 ≤ u) (k : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ G : ℝ, 0 < G ∧ ∀ᶠ T : ℝ in atTop, ∀ (a : ℝ) (y : ℤ) (X : AxisZ),
      SlabCost.Comparison S (v 0) F ε C k a T y u X →
      ∀ i j : ℤ, |(i:ℝ)-y| ≤ A * S.W T → |(j:ℝ)-y| ≤ A * S.W T →
        ∃ p, panel a T X p ∧ p.start = i ∧ p.finish = j ∧ Refill.cost (v 0) p ≤ G * S.B T := by
  have hFC : 0 < F.C := zero_lt_one.trans_le g.C_ge
  have hl3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have hL := far_one hu hA.le
  let Q := far u A + Real.log 3
  have hQ : 0 < Q := by simp only [Q]; linarith
  let G := (1+ε) * (F.C * (1+2*A)^F.m) + C*Q^k
  refine ⟨G, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop S.t₀, g.polynomial, eventually_ge_atTop (C*Q^k),
    Interior.exit_cone f hA g.q_pos one_pos] with T hT poly hsize cone
  intro a y X cost i j hi hj
  have hT0 := f.t₀_pos.trans_le hT
  have hT1 : 1 ≤ T := f.t₀_ge.trans hT
  have hB := f.pos T hT0
  have hW : 0 < S.W T := f.W_pos hT0
  have hz : |(j:ℝ)-i| ≤ 2*A*S.W T := by
    have := abs_sub_le (j:ℝ) y i
    rw [abs_sub_comm (y:ℝ) i] at this
    linarith
  have hcone : |(j:ℝ)-i| ≤ F.q*T := by
    rw [Nat.cast_one, div_one] at cone
    exact hz.trans cone
  have hd : time (before (a+T)) - time (before a) = T := by
    change a+T-a = T; ring
  have h := (cost (before a) (before (a+T)) (.inl rfl) (.inl rfl) le_rfl le_rfl
    (show a < a+T by linarith) i j).2
  rw [hd] at h
  have hw : S.errW T = S.W T := by rw [Scales.errW, max_eq_right hT]
  have hb : S.errB T = S.B T := by rw [Scales.errB, max_eq_right hT]
  have hm : min |(i:ℝ)-y| |(j:ℝ)-y| ≤ A*S.W T := (min_le_left _ _).trans hi
  have hm0 : 0 ≤ min |(i:ℝ)-y| |(j:ℝ)-y| := le_min (abs_nonneg _) (abs_nonneg _)
  have h1 : allowance S T y u T i j = u + Real.log 3 +
      Real.log (2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T) := by
    unfold allowance
    rw [hw, max_eq_right hT1, div_self hT0.ne']
    norm_num
  have h2 : 0 ≤ allowance S T y u T i j := by
    rw [h1]
    linarith [Intervals.log_nonneg (div_nonneg hm0 hW.le)]
  have h3 : allowance S T y u T i j ≤ Q := by
    rw [h1]
    have h4 : Real.log (2 + min |(i:ℝ)-y| |(j:ℝ)-y| / S.W T) ≤ Real.log (2+A) :=
      Real.log_le_log (by positivity) (by linarith [(div_le_iff₀ hW).mpr hm])
    simp only [Q, far]; linarith
  have h5 := pow_le_pow_left₀ h2 h3 k
  obtain ⟨p, ⟨hp, hs, hf⟩, hc⟩ := h hcone
    ((mul_le_mul_of_nonneg_left h5 (by linarith)).trans hsize)
  refine ⟨p, hp, hs, hf, hc.trans ?_⟩
  have h6 : F.Φ T ((j:ℝ)-i) ≤ F.C * S.B T * (1+2*A)^F.m := by
    refine (poly _ hcone).trans ?_
    have : |(j:ℝ)-i| / S.W T ≤ 2*A := (div_le_iff₀ hW).mpr hz
    gcongr
  rw [hb]
  calc _ ≤ (1+ε) * (F.C * S.B T * (1+2*A)^F.m) + C * S.B T * Q^k := by gcongr
    _ = G * S.B T := by simp only [G]; ring

end TetrominoDeposition.Sh.Crossing.Confined.Gain
