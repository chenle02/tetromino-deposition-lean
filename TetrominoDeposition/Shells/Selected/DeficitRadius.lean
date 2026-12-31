/-
Le Chen. Integer radius for the oscillation bound and the case of a singleton. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Loss
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)

def deficit_radius (c C : ℝ) := min (1/4) ((c/(2*C))^2)

lemma deficit_radius_pos {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    0 < deficit_radius c C := lt_min (by norm_num) (by positivity)

lemma deficit_osc {μ : Measure AxisZ} [IsProbabilityMeasure μ] {G : ℤ → AxisZ → ℝ}
    {c C B : ℝ} (hc : 0 < c) (hC : 0 < C) (hB : 0 < B) (ho : Oscillation μ G C)
    {J : Set ℤ} (hJ : Short J (deficit_radius c C*B^2)) {i : ℤ} (hi : i ∈ J) :
    ∃ Z : AxisZ → ℝ, Integrable Z μ ∧ (∫ X, Z X ∂μ) ≤ c*B/2 ∧
      ∀ᵐ X ∂μ, ∀ j ∈ J, |G j X-G i X| ≤ Z X := by
  let w := deficit_radius c C*B^2
  let m := ⌊w⌋₊
  have hsub (j : ℤ) (hj : j ∈ J) : j ∈ siteWindow i m := by
    have eq : ((j-i).natAbs:ℝ) = |(j:ℝ)-i| := by
      rw [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub]
    change |(j:ℝ)-i| ≤ (m:ℝ)
    rw [← eq]
    exact Nat.cast_le.mpr (Nat.le_floor (eq.trans_le (hJ.2.2.2 j hj i hi)))
  by_cases hm : m = 0
  · refine ⟨fun _ => 0,integrable_const _,by rw [integral_zero]; positivity,?_⟩
    filter_upwards with X j hj
    have he : |(j:ℝ)-i| ≤ (m:ℝ) := hsub j hj
    rw [hm,Nat.cast_zero,abs_nonpos_iff,sub_eq_zero] at he
    have hji : j = i := by exact_mod_cast he
    simp [hji]
  obtain ⟨Z,hZ,hg,hz⟩ := ho i m (Nat.one_le_iff_ne_zero.mpr hm)
  refine ⟨Z,hZ,hg.trans ?_,hz.mono fun X hx j hj => hx j (hsub j hj)⟩
  have hl : (m:ℝ) ≤ w :=
    Nat.floor_le (mul_nonneg (deficit_radius_pos hc hC).le (sq_nonneg B))
  have hs : Real.sqrt m ≤ (c/(2*C))*B := by
    rw [Real.sqrt_le_left (by positivity),mul_pow]
    exact hl.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left hs hC.le).trans_eq ?_
  field_simp

end TetrominoDeposition.Shells.Selected
