/-
Le Chen. Proof: a detour out of the cylinder costs more than the direct
way. Only numbers and the cost function occur. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.Interior.Shape
import TetrominoDeposition.Shells.Interior.ExitShape
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Mix.Interior

open Shells.Interior (exit_factor)

/-- The conditions on the numbers for one piece of duration l. N is the additive error and W the
square of the scale. -/
structure ExitFit (Φ : ℝ → ℝ → ℝ) (D d ε N W l : ℝ) : Prop where
  shape : GoodShape Φ
  outer : d < D
  margin : 0 < d
  width : 0 < W
  noise : 0 < N
  eps : 0 < ε
  small : ε < 1/4
  fraction : ∀ e : ℝ, e ≤ 1 → (2*D+d)*e ≤ 2*D → (1+ε)*e ≤ 1-5*ε
  gain : ∀ s x : ℝ, 0 ≤ s → s ≤ l → d*W ≤ |x| → N ≤ ε*Φ s x

variable {Φ : ℝ → ℝ → ℝ} {D d ε N W l s z x : ℝ}

lemma ExitFit.leg (hb : ExitFit Φ D d ε N W l) (hs : 0 ≤ s) (hl : s ≤ l) (hz : |z| ≤ 2*D*W)
    (hx : |z|+d*W ≤ |x|) (hsign : 0 ≤ z*x) :
    (1+ε)*Φ l z + 4*N ≤ (1-ε)*Φ s x := by
  obtain ⟨e, he, he', hze, hc⟩ := exit_factor hb.margin hb.outer hb.width hz hx hsign
  have hd := hb.gain s x hs hl (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hx)
  have hu := mul_le_mul_of_nonneg_left (hb.shape.contract s l x e hs hl he he')
    (show 0 ≤ 1+ε from add_nonneg zero_le_one hb.eps.le)
  have hp := mul_le_mul_of_nonneg_right (hb.fraction e he' hc) (hb.shape.nonneg s x hs)
  rw [← hze] at hu
  linarith only [hu, hp, hd]

/-- The path goes from i over k, outside the cylinder, to j. -/
lemma ExitFit.split (hb : ExitFit Φ D d ε N W l) {s' i j y k : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hl : s+s' = l) (hi : |i-y| ≤ (D-d)*W) (hj : |j-y| ≤ (D-d)*W) (hk : D*W < |k-y|) :
    (1+ε)*Φ l (i-j) + 4*N ≤ (1-ε)*Φ s (i-k) + (1-ε)*Φ s' (k-j) := by
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁, hj₂⟩ := abs_le.mp hj
  have hdW := mul_pos hb.margin hb.width
  have hz : |i-j| ≤ 2*D*W := abs_le.mpr (by constructor <;> linarith)
  have he : 0 ≤ 1-ε := by linarith [hb.small]
  have L := le_add_of_nonneg_right (a := (1-ε)*Φ s (i-k))
    (mul_nonneg he (hb.shape.nonneg s' (k-j) hs'))
  have R := le_add_of_nonneg_left (a := (1-ε)*Φ s' (k-j))
    (mul_nonneg he (hb.shape.nonneg s (i-k) hs))
  rcases lt_abs.mp hk with hkp | hkn <;> rcases le_total i j with hij | hji
  · refine le_trans (hb.leg hs (by linarith) hz ?_ ?_) L
    · rw [abs_of_nonpos (sub_nonpos.mpr hij)]
      exact le_trans (by linarith) (neg_le_abs _)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij) (by linarith)
  · refine le_trans (hb.leg hs' (by linarith) hz ?_ ?_) R
    · rw [abs_of_nonneg (sub_nonneg.mpr hji)]
      exact le_trans (by linarith) (le_abs_self _)
    · exact mul_nonneg (sub_nonneg.mpr hji) (by linarith)
  · refine le_trans (hb.leg hs' (by linarith) hz ?_ ?_) R
    · rw [abs_of_nonpos (sub_nonpos.mpr hij)]
      exact le_trans (by linarith) (neg_le_abs _)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hij) (by linarith)
  · refine le_trans (hb.leg hs (by linarith) hz ?_ ?_) L
    · rw [abs_of_nonneg (sub_nonneg.mpr hji)]
      exact le_trans (by linarith) (le_abs_self _)
    · exact mul_nonneg (sub_nonneg.mpr hji) (by linarith)

/-- The gain over the noise, from the linear lower bound at the full piece. -/
lemma leg_gain (hΦ : GoodShape Φ) {A A' C E : ℝ} (he : 0 < ε) (hC : 0 < C)
    (hA : 0 < A) (hA' : 0 < A') (h1 : A' ^ 2 ≤ d * A ^ 2)
    (h2 : E * C * A' ≤ ε * d * A)
    (hlin : ∀ x : ℝ, A' ^ 2 ≤ |x| → A' * (|x| / A' ^ 2) ≤ C * Φ l x) {s x : ℝ} (hs : 0 ≤ s)
    (hsl : s ≤ l) (hx : d * A ^ 2 ≤ |x|) : E * A ≤ ε * Φ s x := by
  have h3 := hlin x (h1.trans hx)
  have h4 := hΦ.anti x hs hsl
  have h5 : A' * (|x| / A' ^ 2) = |x| / A' := by field_simp
  rw [h5, div_le_iff₀ hA'] at h3
  have h6 : d * A ^ 2 ≤ C * Φ s x * A' :=
    hx.trans (h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hC.le) hA'.le))
  have h7 : E * A * (C * A') ≤ ε * Φ s x * (C * A') := by
    calc E * A * (C * A') = E * C * A' * A := by ring
      _ ≤ ε * d * A * A := mul_le_mul_of_nonneg_right h2 hA.le
      _ = ε * (d * A ^ 2) := by ring
      _ ≤ ε * (C * Φ s x * A') := mul_le_mul_of_nonneg_left h6 he.le
      _ = _ := by ring
  exact le_of_mul_le_mul_right h7 (mul_pos hC hA')

end TetrominoDeposition.Mix.Interior
