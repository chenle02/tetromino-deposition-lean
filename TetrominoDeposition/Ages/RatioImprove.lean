/-
Le Chen. A common scale with half the linear growth of the flat envelope. Book, Chapter 14.
Here D is the fourth root of the packing ratio.
-/
module

public import TetrominoDeposition.Ages.RatioImproveSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma ratio_improve {K : ℝ} (hK : 1 ≤ K) (a c C : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ U : ℝ, 1 ≤ U →
      ∃ R : ℝ, 2 ≤ R ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω},
      X.ScoreBounds a c C →
      (∀ t T : ℝ, 1 ≤ t → t ≤ T →
        X.envelope 0 (1/8) T ≤ K*(T/t)*X.envelope 0 (1/8) t) →
      (∀ t : ℝ, 1 ≤ t → ∃ m : ℝ, 1 ≤ m ∧ m ≤ U ∧ ∀ l : ℝ, D^2*m*t ≤ l →
        l ≤ D^3*m*t → X.fluct l 0 ≤ ε*(l/t)*X.envelope 0 (1/8) t) →
      ∀ t : ℝ, 1 ≤ t → X.envelope 0 (1/8) (R*t) ≤ R*X.envelope 0 (1/8) t/2 := by
  have hK₀ := zero_lt_one.trans_le hK
  have hK₂ : 2 ≤ 4*K := by linarith only [hK]
  refine ⟨1/(4*K),by positivity,max (4*K) ((2*K^2)^2),
    hK₂.trans (le_max_left _ _),?_⟩
  intro D hD U hU
  obtain ⟨hd,hsq⟩ := max_le_iff.mp hD
  have hD₂ := hK₂.trans hd
  have hD₁ := one_le_two.trans hD₂
  have hD₀ := zero_lt_one.trans_le hD₁
  let R := D^3*U
  have hR : 2 ≤ R := hD₂.trans ((le_self_pow₀ hD₁ (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) hU))
  refine ⟨R,hR,?_⟩
  intro Ω _ X hb hlin hfl t ht
  obtain ⟨m,hm,hmU,hl⟩ := hfl t ht
  have ht₀ := zero_lt_one.trans_le ht
  let s := D^2*m*t
  have hs : D*t ≤ s := mul_le_mul_of_nonneg_right
    ((le_self_pow₀ hD₁ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg D) hm)) ht₀.le
  have hts := (le_mul_of_one_le_left ht₀.le hD₁).trans hs
  have hs₁ := ht.trans hts
  have he : D^3*m*t = D*s := by rw [pow_succ',mul_assoc D _ m,mul_assoc D _ t]
  rw [he] at hl
  have hw := ratio_improve_split hK hd hsq ht hs hb ha (hlin t s ht hts) hl
  have hxs : D*s ≤ R*t := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmU (by positivity)) ht₀.le
  have hx := one_le_mul_of_one_le_of_one_le hD₁ hs₁
  have hx₀ := zero_lt_one.trans_le hx
  have hR₀ := zero_lt_two.trans_le hR
  refine (hlin (D*s) (R*t) hx hxs).trans ?_
  calc
    _ = (R*t/(D*s))*(2*K*X.envelope 0 (1/8) (D*s))/2 := by ring
    _ ≤ (R*t/(D*s))*(D*s/t*X.envelope 0 (1/8) t)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) zero_le_two
    _ = _ := by field_simp

end TetrominoDeposition.Ages.Diagram
