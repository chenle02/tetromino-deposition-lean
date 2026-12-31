/-
Le Chen. Pick an age attaining the envelope, then compare it with a later age. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.EnvelopeBudget
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}

lemma cut_peak {a c C u θ T P L : ℝ} (hs : X.ScoreBounds a c C) (hu : |u| ≤ a)
    (hC : 0 < C) (hT : 1 ≤ T) (hP : 1 ≤ P) (hL : P ≤ L) (hθ : 0 < θ) :
    ∃ r ∈ Icc 1 T, let D := X.budget u θ T P r
      D = P*(1+X.fluct r u) ∧ D ≤ L*(1+C)*r ∧ X.envelope u θ T ≤ T^θ*D := by
  obtain ⟨r,hr,he⟩ := envelope_attained (θ := θ) hs hu hT
  have hr₀ := zero_lt_one.trans_le hr.1
  have hT₀ := zero_lt_one.trans_le hT
  have hD : X.budget u θ T P r = P*(1+X.fluct r u) := by
    rw [budget,he,mul_assoc,mul_assoc (1+X.fluct r u),
      ← Real.mul_rpow (div_nonneg hT₀.le hr₀.le) (div_nonneg hr₀.le hT₀.le),
      div_mul_div_cancel₀ hr₀.ne',div_self hT₀.ne',Real.one_rpow,mul_one]
  have hf := ((hs.1 u (hu.trans (le_add_of_nonneg_right zero_le_one))).1 r hr₀.le).2.2
  have hp := add_nonneg zero_le_one (X.fluct_nonneg r u)
  refine ⟨r,hr,hD,?_,?_⟩
  · have h₁ : 1 + X.fluct r u ≤ (1+C)*r := by
      rw [add_mul,one_mul]
      exact add_le_add hr.1 (hf.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_self_iff.mpr (Or.inr hr.1)) hC.le))
    rw [hD,mul_assoc L]
    exact mul_le_mul hL h₁ hp (zero_le_one.trans (hP.trans hL))
  rw [he,mul_comm (1+X.fluct r u),hD]
  exact mul_le_mul (Real.rpow_le_rpow (div_nonneg hT₀.le hr₀.le)
    (div_le_self hT₀.le hr.1) hθ.le) (le_mul_of_one_le_left hp hP) hp
    (Real.rpow_nonneg hT₀.le θ)

lemma cut_peak_finish {L D F Z U : ℝ} (hL : 1 ≤ L) (hU : 1 ≤ U)
    (hF : 0 ≤ F) (hZ : 0 ≤ Z) (hd : D ≤ L*(1+F))
    (hp : U ≤ D → Z ≤ D/U → F ≤ (1/(2*L))*D) :
    D ≤ (U+2*L)*(1+Z) := by
  have hu := zero_lt_one.trans_le hU
  have hl := mul_pos zero_lt_two (zero_lt_one.trans_le hL)
  have hb : U*(1+Z) ≤ (U+2*L)*(1+Z) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hl.le) (add_nonneg zero_le_one hZ)
  rcases le_total D U with h | h
  · exact h.trans ((le_mul_of_one_le_right hu.le (le_add_of_nonneg_right hZ)).trans hb)
  rcases le_total (D/U) Z with hz | hz
  · have h' := (div_le_iff₀ hu).mp hz
    exact le_trans (by linarith only [h',hu]) hb
  have h' := hp h hz
  rw [one_div,inv_mul_eq_div] at h'
  have hf := mul_le_mul (le_refl (2*L)) h' hF hl.le
  rw [mul_div_cancel₀ _ hl.ne'] at hf
  have hsmall : D ≤ 2*L := by linarith only [hd,hf]
  exact hsmall.trans ((le_add_of_nonneg_left hu.le).trans
    (le_mul_of_one_le_right (add_nonneg hu.le hl.le) (le_add_of_nonneg_right hZ)))

end TetrominoDeposition.Ages.Diagram
