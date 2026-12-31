/-
Le Chen. The two upper ratios for widths and the gain in height on a panel. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerReady
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Variables (Scales)

variable {S : Scales} {v : ℝ → ℝ} {M d D s t : ℝ}

lemma power_width_pos (h : S.Physical v) (ht : 0 < t) :
    0 < S.W t := pow_pos (h.pos t ht) 2

lemma power_width_mono (h : S.Physical v) (hs : 0 < s) (ht : s ≤ t) :
    S.W s ≤ S.W t :=
  pow_le_pow_left₀ (h.pos s hs).le (h.mono hs (hs.trans_le ht) ht) 2

lemma power_width_linear (h : S.Physical v) (hs : S.t₀ ≤ s) (ht : s ≤ t) :
    S.W t ≤ t/s*S.W s := by
  have hs₀ := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have ht₀ := hs₀.trans_le ht
  have hu := pow_le_pow_left₀ (div_pos (h.pos t ht₀) (h.pos s hs₀)).le
    (h.ratios s t hs ht).2.2 2
  rw [div_pow,Real.sq_sqrt (div_pos ht₀ hs₀).le] at hu
  exact (div_le_iff₀ (power_width_pos h hs₀)).mp hu

lemma power_width_strict (h : S.Physical v) (ht : S.t₀ ≤ t) {m : ℝ} (hm : 1 ≤ m) :
    S.W (m*t) ≤ S.R^2*m^(2*S.b)*S.W t := by
  have ht₀ := zero_lt_one.trans_le (h.t₀_ge.trans ht)
  have hu := le_mul_of_one_le_left ht₀.le hm
  have hs := (h.ratios t (m*t) ht hu).2.1
  rw [mul_div_cancel_right₀ _ ht₀.ne'] at hs
  have hp := pow_le_pow_left₀ (div_pos (h.pos _ (ht₀.trans_le hu)) (h.pos t ht₀)).le hs 2
  rw [div_pow,mul_pow,← Real.rpow_two (m^S.b),← Real.rpow_mul (zero_le_one.trans hm),
    mul_comm S.b] at hp
  exact (div_le_iff₀ (power_width_pos h ht₀)).mp hp

lemma PowerReady.panel_start (hr : PowerReady S M d D) (h : S.Physical v) (hs : S.t₀ ≤ s) :
    s ≤ panelLength M d s ∧ 4*S.B s ≤ S.B (panelLength M d s) := by
  have hs₀ := zero_lt_one.trans_le (h.t₀_ge.trans hs)
  have hl : s ≤ panelLength M d s :=
    le_mul_of_one_le_right hs₀.le (one_le_two.trans hr.panels)
  have hp := (h.ratios s _ hs hl).1
  rw [panelLength,mul_div_cancel_left₀ _ hs₀.ne'] at hp
  exact ⟨hl,(le_div_iff₀ (h.pos s hs₀)).mp
    (((le_div_iff₀ (zero_lt_one.trans_le h.R_ge)).mpr hr.gain).trans hp)⟩

end TetrominoDeposition.Shells.Diameter
