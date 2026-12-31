/-
Le Chen. Fitting each enlarged connection interval inside the return band. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target
public import TetrominoDeposition.Ring.ConditionalBox.Level
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined Box

/-- A real interval of diameter strictly smaller than L contains at
most one lift of each residue. -/
lemma inject_band {L : ℕ} {z d : ℝ} (hd : 2*d < (L:ℝ)) :
    InjOn (fun x : ℤ => (x : ZMod L)) {x : ℤ | |(x:ℝ)-z| ≤ d} := by
  intro x hx y hy he
  have hl : (L:ℤ) ∣ y - x := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  by_contra h
  have hm : (L:ℤ) ≤ |y-x| :=
    Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h))) (by
      rcases abs_choice (y-x) with ha | ha <;> rw [ha]
      · exact hl
      · exact dvd_neg.mpr hl)
  have hreal : (L:ℝ) ≤ |(y:ℝ)-x| := by exact_mod_cast hm
  exact hd.not_ge (hreal.trans ((abs_sub_le _ z _).trans
    (by rw [abs_sub_comm z,two_mul]; exact add_le_add hy hx)))

/-- A time piece lasts long enough to test a join. Its spatial band,
including the offset of the starting site from the chosen bin centre,
fits inside the prescribed radius about that site. -/
lemma subdivision {B : ℝ → ℝ} {t₀ a R K p u T : ℝ} {j : ℕ}
    (hr : firstRatios B t₀ a R) (hK : 1 ≤ K) (hp : 1 ≤ p) (hu : 1 ≤ u)
    (ht : t₀ ≤ (2:ℝ)^j) (hk : K*u^p ≤ 2^j) (hg : 32*K*R*u^p ≤ ((2:ℝ)^j)^a)
    (hT : t₀ ≤ T) (hs : 4^j ≤ T) :
    let l := T / 2^j
    let b := B T
    let w := B l
    K*u^p ≤ l ∧ 0 < w ∧ b^2 ≤ 2^j*w^2 ∧ K*w^2*u^p + w^2 ≤ b^2/16 ∧
      K*w*u^p ≤ b := by
  intro l b w
  have hX : 1 ≤ (2:ℝ)^j := one_le_pow₀ one_le_two
  have hxl : (2:ℝ)^j ≤ l := (le_div_iff₀ (by positivity)).mpr
    (by rw [← mul_pow]; norm_num; exact hs)
  have htl := ht.trans hxl
  obtain ⟨hw',hcmp⟩ := width_comparison hr hT htl
  have hw : 0 < w := hr.2.2.2.1 _ htl
  have hb : 0 < b := hr.2.2.2.1 _ hT
  have hpos := zero_lt_one.trans_le (hr.1.trans hT)
  have hR := zero_lt_one.trans_le hr.2.2.1
  have h := (hr.2.2.2.2.2 _ _ htl (div_le_self hpos.le hX)).1
  rw [div_div_cancel₀ hpos.ne'] at h
  have hcost : 32 * (K*w*u^p) ≤ b := by
    apply le_of_mul_le_mul_right _ hR
    calc
      _ = 32*K*R*u^p*w := by ring
      _ ≤ ((2:ℝ)^j)^a * w := mul_le_mul_of_nonneg_right hg hw.le
      _ ≤ _ := (div_le_div_iff₀ hR hw).mp h
  have hsmall : 32 * (K*w^2*u^p) ≤ b^2 := by
    calc
      _ = 32 * (K*w*u^p)*w := by ring
      _ ≤ b*b := mul_le_mul hcost hw' hw.le hb.le
      _ = _ := (sq _).symm
  have hlarge : w^2 ≤ K*w^2*u^p :=
    (le_mul_of_one_le_left (sq_nonneg _) hK).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hu (zero_le_one.trans hp)))
  exact ⟨hk.trans hxl, hw, hcmp, by linarith only [hsmall,hlarge],
    by linarith only [hcost,hb]⟩

end TetrominoDeposition.Ring.Returns
