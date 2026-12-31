/-
Le Chen. Cylinder exit comparison. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.ExitShape
public import TetrominoDeposition.Shells.Interior.ExitGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)
open Variables (Scales Shape)
open Diameter

/-- The piece length is l and the full height and width scales are B,W.
The lower bound on long displacements uses only the piece scale. -/
structure ExitBounds (F : Shape) (D d ε E B W l : ℝ) : Prop where
  outer : d < D
  margin : 0 < d
  width : 0 < W
  height : 0 < B
  noise : 0 < E
  eps : 0 < ε
  small : ε < 1/4
  fraction : ∀ e : ℝ, e ≤ 1 → (2*D+d)*e ≤ 2*D → (1+ε)*e ≤ 1-5*ε
  gain : ∀ s x : ℝ, 0 ≤ s → s ≤ l → d*W ≤ |x| → E*B ≤ ε*F.Φ s x

variable {S : Scales} {v : ℝ → ℝ} {F : Shape} {B₀ D d ε E B W l s z x : ℝ}

lemma ExitBounds.leg (hb : ExitBounds F D d ε E B W l) (hf : F.Valid S v B₀)
    (hs : 0 ≤ s) (hl : s ≤ l) (hz : |z| ≤ 2*D*W) (hx : |z|+d*W ≤ |x|)
    (hsign : 0 ≤ z*x) :
    (1+ε)*F.Φ l z + 4*(E*B) ≤ (1-ε)*F.Φ s x := by
  obtain ⟨e,he,he',hze,hc⟩ := exit_factor hb.margin hb.outer hb.width hz hx hsign
  have hd := hb.gain s x hs hl (le_trans (le_add_of_nonneg_left (abs_nonneg _)) hx)
  have hu := mul_le_mul_of_nonneg_left (exit_contract hf hs hl he he' hze)
    (show 0 ≤ 1+ε from add_nonneg zero_le_one hb.eps.le)
  have hp := mul_le_mul_of_nonneg_right (hb.fraction e he' hc) (hf.nonneg s x hs)
  linarith only [hu,hp,hd]

lemma ExitBounds.split (hb : ExitBounds F D d ε E B W l) (hf : F.Valid S v B₀)
    {s' i j y k : ℝ} (hs : 0 ≤ s) (hs' : 0 ≤ s') (hl : s+s' = l)
    (hi : |i-y| ≤ (D-d)*W) (hj : |j-y| ≤ (D-d)*W) (hk : D*W < |k-y|) :
    (1+ε)*F.Φ l (j-i) + 4*(E*B) ≤ (1-ε)*F.Φ s (k-i) + (1-ε)*F.Φ s' (j-k) := by
  obtain ⟨hi₁,hi₂⟩ := abs_le.mp hi
  obtain ⟨hj₁,hj₂⟩ := abs_le.mp hj
  have hz : |j-i| ≤ 2*D*W := abs_le.mpr (by
    constructor <;> linarith [mul_pos hb.margin hb.width])
  have he : 0 ≤ 1-ε := by linarith [hb.small]
  have L := le_add_of_nonneg_right (a := (1-ε)*F.Φ s (k-i))
    (mul_nonneg he (hf.nonneg s' (j-k) hs'))
  have R := le_add_of_nonneg_left (a := (1-ε)*F.Φ s' (j-k))
    (mul_nonneg he (hf.nonneg s (k-i) hs))
  rcases lt_abs.mp hk with hkp|hkn <;> rcases le_total i j with hij|hji
  · refine le_trans (hb.leg hf hs (by linarith) hz ?_ ?_) L
    · rw [abs_of_nonneg (sub_nonneg.mpr hij)]
      exact le_trans (by linarith) (le_abs_self _)
    · exact mul_nonneg (sub_nonneg.mpr hij) (by linarith [mul_pos hb.margin hb.width])
  · refine le_trans (hb.leg hf hs' (by linarith) hz ?_ ?_) R
    · rw [abs_of_nonpos (sub_nonpos.mpr hji)]
      exact le_trans (by linarith) (neg_le_abs _)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hji)
        (by linarith [mul_pos hb.margin hb.width])
  · refine le_trans (hb.leg hf hs' (by linarith) hz ?_ ?_) R
    · rw [abs_of_nonneg (sub_nonneg.mpr hij)]
      exact le_trans (by linarith) (le_abs_self _)
    · exact mul_nonneg (sub_nonneg.mpr hij) (by linarith [mul_pos hb.margin hb.width])
  · refine le_trans (hb.leg hf hs (by linarith) hz ?_ ?_) L
    · rw [abs_of_nonpos (sub_nonpos.mpr hji)]
      exact le_trans (by linarith) (neg_le_abs _)
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hji)
        (by linarith [mul_pos hb.margin hb.width])

end TetrominoDeposition.Shells.Interior
