/-
Le Chen. Scales for the two extensions at duration at least s. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.BridgeScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales Shape)

variable {S : Scales} {F : Shape} {v : ℝ → ℝ} {B₀ s u C : ℝ} {k : ℕ}

structure BridgeReady (S : Scales) (F : Shape) (C u s : ℝ) (k : ℕ) : Prop where
  base : S.t₀ ≤ s
  cone : S.W s ≤ F.q * s
  long : C * (bridgeLog u)^k ≤ s
  poly : ∀ x, |x| ≤ F.q * s → F.Φ s x ≤ F.C * S.B s * (1 + |x| / S.W s)^F.m

lemma bridge_ready (h : S.Physical v) (hf : F.Valid S v B₀) (C u : ℝ) (k : ℕ) :
    ∀ᶠ s : ℝ in atTop, BridgeReady S F C u s k := by
  filter_upwards [eventually_ge_atTop S.t₀,
    Interior.exit_cone h (show 0 < (1/2:ℝ) by norm_num) hf.q_pos (show 0 < (1:ℕ) by decide),
    eventually_ge_atTop (C * (bridgeLog u)^k),hf.polynomial] with s hs hq hl hp
  exact ⟨hs,by norm_num at hq; exact hq,hl,hp⟩

lemma bridge_shape (h : S.Physical v) (hf : F.Valid S v B₀)
    (hr : BridgeReady S F C u s k) {d x : ℝ} (hd : s ≤ d) (hx : |x| ≤ S.W s) :
    F.Φ d x ≤ F.C * S.B s * 2^F.m := by
  have hs := zero_lt_one.trans_le (h.t₀_ge.trans hr.base)
  have hw := Diameter.power_width_pos h hs
  have hq : 1 + |x| / S.W s ≤ 2 := by
    linarith only [(div_le_one hw).mpr hx]
  refine (hf.decreasing s d x hs.le hd).trans ((hr.poly x (hx.trans hr.cone)).trans ?_)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hq _)
    (mul_nonneg (zero_le_one.trans hf.C_ge) (h.pos s hs).le)

def bridgeSize (F : Shape) (C u : ℝ) (k : ℕ) :=
  (1+(1:ℝ)/8) * F.C * 2^F.m + 2*C*(bridgeLog u)^k

lemma bridge_size_pos (hf : F.Valid S v B₀) (hC : 1 ≤ C) (hu : 1 ≤ u) :
    0 < bridgeSize F C u k := by
  have := bridge_log_pos hu
  have := zero_lt_one.trans_le hf.C_ge
  have := zero_lt_one.trans_le hC
  unfold bridgeSize
  positivity

end TetrominoDeposition.Shells.Free
