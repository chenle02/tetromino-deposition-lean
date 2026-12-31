/-
Le Chen. T:sh-order, I11a. P:sh-bar-count A1. Book, Chapter 20. The separation factor
works for any attaining slope.
-/
module

public import TetrominoDeposition.Sh.UprightOrdinaryProofContinuation

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Ordinary

open Graphical Shells Shells.Variables

open Dual

variable {S : Scales} {v : ℝ → ℝ}

/-- The power and quotient argument of `Shells.Dual.Standing.support_clause`, with a given
maximizer. This applies independently to all maximizers at a corner. -/
lemma half (h : Standing S v) {l q qP CP B₀ δ : ℝ} (hl : 0 ≤ l)
    (hmax : ∀ p, p * q - kappa v p ≤ l * q - kappa v l)
    (hpow : ∀ q', 0 < q' → q' ≤ qP → ∀ l', 0 < l' → l' ≤ 1 →
      BddAbove (values v q') ∧ BddAbove (values v (l' * q')) ∧
      phi v (l' * q') ≤ CP * l' ^ (1 + S.a) * phi v q')
    (hB₃ : 3 ≤ B₀) (hkey : CP * (3 / B₀) ^ (1 + S.a) * B₀ ≤ 1) (hCP : 0 < CP)
    (hδq : B₀ * δ < q) (hδP : B₀ * δ ≤ qP)
    {w p : ℝ} (hw : |w| ≤ δ) (hw0 : w ≠ 0) (hp : p ∈ Icc (-l) l)
    (hpe : Phi v l 1 w = p * w - 1 * kappa v p) {w' : ℝ} (hw' : B₀ * |w| ≤ |w'|) :
    Phi v l 1 w + p * (w' - w) ≤ Phi v l 1 w' / 2 := by
  have hB : 0 < B₀ := by linarith
  set aw := |w| with haw
  have haw0 : 0 < aw := abs_pos.mpr hw0
  -- 2 |w| |p| ≤ Φ(1, 3|w|)
  set d := if 0 ≤ p then 2 * aw else -(2 * aw) with hd
  have hpd : p * d = 2 * aw * |p| := by
    simp only [hd]; split_ifs with hp0
    · rw [abs_of_nonneg hp0]; ring
    · rw [abs_of_neg (not_le.mp hp0)]; ring
  have hwd : |w + d| ≤ |3 * aw| := by
    rw [abs_of_pos (by positivity : (0:ℝ) < 3 * aw)]
    have : |d| = 2 * aw := by simp only [hd]; split_ifs <;> simp [abs_of_pos haw0]
    calc |w + d| ≤ |w| + |d| := abs_add_le _ _
      _ = 3 * aw := by rw [this]; ring
  have h1 : 2 * aw * |p| ≤ Phi v l 1 (3 * aw) := by
    have hle := h.le_Phi hl (t := 1) (x := w + d) hp
    have hmono := h.Phi_abs_mono hl hwd 1
    have hnn := h.Phi_nonneg hl 1 w
    rw [hpe] at hnn
    nlinarith
  -- the dual power from B₀|w| down to 3|w|
  have hBw : 0 < B₀ * aw := by positivity
  have hBwP : B₀ * aw ≤ qP := le_trans (mul_le_mul_of_nonneg_left hw hB.le) hδP
  have hBwq : B₀ * aw < q := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hw hB.le) hδq
  have hl3 : 0 < 3 / B₀ := by positivity
  have hl31 : 3 / B₀ ≤ 1 := (div_le_one hB).mpr hB₃
  obtain ⟨hbB, hb3, hpw⟩ := hpow (B₀ * aw) hBw hBwP (3 / B₀) hl3 hl31
  have e3 : 3 / B₀ * (B₀ * aw) = 3 * aw := by field_simp
  rw [e3] at hb3 hpw
  have h2 : Phi v l 1 (3 * aw) ≤ phi v (3 * aw) := h.Phi_le_phi hl hb3
  obtain ⟨-, hphiB⟩ := h.phi_eq_Phi hl hmax (x := B₀ * aw)
    (by rw [abs_of_pos hBw]; exact hBwq.le)
  rw [hphiB] at hpw
  -- the quotient from B₀|w| up to |w'|
  have hq := h.Phi_quot hl hBw hw'
  rw [h.Phi_abs hl 1 w'] at hq
  set X := Phi v l 1 (B₀ * aw)
  have hX0 : 0 ≤ X := h.Phi_nonneg hl 1 _
  have hY0 : 0 ≤ Phi v l 1 w' := h.Phi_nonneg hl 1 w'
  set k := CP * (3 / B₀) ^ (1 + S.a) with hk
  have hk0 : 0 ≤ k := by positivity
  -- 2 aw |p| ≤ k X
  have h3 : 2 * aw * |p| ≤ k * X := by linarith
  -- |p| |w'| ≤ Φ(1,w') / 2
  have hw'0 : 0 ≤ |w'| := abs_nonneg w'
  have h4 : 2 * aw * (|p| * |w'|) ≤ k * B₀ * aw * Phi v l 1 w' := by
    calc 2 * aw * (|p| * |w'|) = (2 * aw * |p|) * |w'| := by ring
      _ ≤ (k * X) * |w'| := mul_le_mul_of_nonneg_right h3 hw'0
      _ = k * (|w'| * X) := by ring
      _ ≤ k * (B₀ * aw * Phi v l 1 w') := mul_le_mul_of_nonneg_left hq hk0
      _ = k * B₀ * aw * Phi v l 1 w' := by ring
  have h5 : |p| * |w'| ≤ Phi v l 1 w' / 2 := by
    have hkB : k * B₀ ≤ 1 := hkey
    have : 2 * aw * (|p| * |w'|) ≤ aw * Phi v l 1 w' := by
      calc _ ≤ k * B₀ * aw * Phi v l 1 w' := h4
        _ ≤ 1 * aw * Phi v l 1 w' := by gcongr
        _ = aw * Phi v l 1 w' := by ring
    nlinarith
  have hpw' : p * w' ≤ |p| * |w'| := (le_abs_self _).trans (abs_mul p w').le
  have hk' := h.kappa_nonneg p
  rw [hpe]
  linarith

end TetrominoDeposition.Sh.Upright.Ordinary
