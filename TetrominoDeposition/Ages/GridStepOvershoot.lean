/-
Le Chen. The one-launch overshoot and an arbitrarily small centring error. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridStepBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω} {r e ε : ℝ}

/-- The centring rate v is fixed before refining the grid. The estimate
then holds for every slope and every reachable starting point. -/
lemma gridStep_centred (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (v : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ x w b, X.HasScore (e-q) (q-p) w x y ω b →
        |x-y| ≤ 1 ∧ |b - (q-p)*v| ≤ 1 + |w| + ε := by
  have hv := add_pos_of_nonneg_of_pos (abs_nonneg (X.drift+v)) zero_lt_one
  filter_upwards [gridStep_hasScore hn hr hre F,gridStep_mesh hr (div_pos hε hv)]
    with n h hm p q hpq y hy x w b hb
  obtain ⟨hd,k,h₀,h₁,_,he⟩ := h p q hpq y hy x w b hb
  have hqp := sub_nonneg.mpr hpq.le
  have hcent : |(q-p)*(X.drift+v)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg hqp]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hqp).trans
      ((lt_div_iff₀ hv).mp (hm p q hpq)).le
  have hdx : |(x : ℝ)-y| ≤ 1 := by exact_mod_cast hd
  have htilt : |w * ((x : ℝ)-y)| ≤ |w| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg w) hdx
  have hheight : |X.d * k| ≤ 1 := by
    have hk : 0 ≤ (k : ℝ) := by exact_mod_cast h₀
    have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast h₁
    have hl : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.property.2
    rw [abs_of_nonneg (mul_nonneg X.d_pos.le hk)]
    exact (mul_le_of_le_one_right X.d_pos.le hk').trans hl
  refine ⟨hd,?_⟩
  rw [show b - (q-p)*v = (X.d*k + w*((x : ℝ)-y)) - (q-p)*(X.drift+v) by rw [he]; ring]
  exact (abs_sub _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hheight htilt)) hcent)

lemma gridStep_overshoot (hn : good (X.N ω)) (hr : 0 ≤ r) (hre : r ≤ e)
    (F : Finset ℤ) (v : ℝ) :
    ∀ᶠ n in atTop, ∀ p q, GridStep (suffixGrid r n) p q →
      ∀ y ∈ F, ∀ x w b, |w| ≤ 2 → X.HasScore (e-q) (q-p) w x y ω b →
        |x-y| ≤ 1 ∧ |b - (q-p)*v| ≤ 4 := by
  filter_upwards [gridStep_centred hn hr hre F v zero_lt_one] with n h p q hpq y hy x w b hw hb
  obtain ⟨hd,hs⟩ := h p q hpq y hy x w b hb
  exact ⟨hd,by linarith only [hs,hw]⟩

end Diagram

end TetrominoDeposition.Ages
