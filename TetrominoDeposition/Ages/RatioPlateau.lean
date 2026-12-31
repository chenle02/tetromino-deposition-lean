/-
Le Chen. A common packing estimate throughout an interval of ages. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.RatioPlateauPack
public import TetrominoDeposition.Ages.RatioPlateauStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

lemma ratio_plateau {K ε D : ℝ} (hK : 1 ≤ K) (he : 0 < ε) (hD : 2 ≤ D) :
    ∃ U : ℝ, 1 ≤ U ∧ ∀ (f : ℝ → ℝ) {t B : ℝ}, 0 < t → 0 < B →
      (∀ s, 0 ≤ s → 0 ≤ f s) →
      (∀ r s, 0 ≤ r → 0 ≤ s → f (r+s) ≤ f r + f s) →
      (∀ s, 0 ≤ s → f s ≤ K*(1+s/t)*B) →
      ∃ m : ℝ, 1 ≤ m ∧ m ≤ U ∧ ∀ l : ℝ, D^2*m*t ≤ l → l ≤ D^3*m*t →
        ∀ (n : ℕ) (r : ℝ), 0 ≤ r → r ≤ m*t → l = n*(m*t)+r →
          n*f (m*t)+f r - f l ≤ (ε+4*K/D)*(l/t)*B := by
  have hD₁ := one_le_two.trans hD
  have hD₀ := zero_lt_one.trans_le hD₁
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨U,hU,hs⟩ := ratio_plateau_step (K := K) he hD₁
  refine ⟨U,hU,?_⟩
  intro f t B ht hB hn ha hb
  obtain ⟨m,hm,hmU,hdrop⟩ := hs f ht hB hn hb
  refine ⟨m,hm,hmU,?_⟩
  intro l hl hu n r hr hr' hpack
  have ht' : t ≤ m*t := le_mul_of_one_le_left ht.le hm
  have hm' := ht.trans_le ht'
  have hl' : D*(m*t) ≤ l := by
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hD₁ two_ne_zero) (zero_le_one.trans hm)) ht.le).trans hl
  have htl := (ht'.trans (le_mul_of_one_le_left hm'.le hD₁)).trans hl'
  have hu' : D*l ≤ D^4*m*t :=
    (mul_le_mul_of_nonneg_left hu hD₀.le).trans_eq (by ring)
  have hlo := ratio_plateau_compare hK₀ hD₀ ht hB hn ha hb htl hu'
  have hhi := ratio_plateau_pack hK₀ hD₀ ht hB hn hb ht' hl' hr hr' hpack
  have hsum : f (m*t)/(m*t/t*B) + 2*K/D ≤ f l/(l/t*B) + (ε+4*K/D) := by
    rw [show 4*K/D = 2*K/D + 2*K/D by ring]
    linarith only [hdrop,hlo]
  have hp := mul_pos (div_pos (ht.trans_le htl) ht) hB
  refine (sub_le_sub (hhi.trans (mul_le_mul_of_nonneg_right hsum hp.le))
    (le_refl (f l))).trans_eq ?_
  rw [add_mul,div_mul_cancel₀ _ hp.ne']
  ring

end TetrominoDeposition.Ages.Diagram
