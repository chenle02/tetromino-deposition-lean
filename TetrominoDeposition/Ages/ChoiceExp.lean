/-
Le Chen. One exponential parameter for either direction of a displacement. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ChoiceExpCentre
public import TetrominoDeposition.Ages.Horizon
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Ages.Diagram

universe v

lemma choice_exp {k K : ℝ} (hk : 0 < k) (hK : 0 < K) :
    ∃ t : ℝ, 0 < t ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
      {u r D w : ℝ} {Z : Ω → ℤ}, X.GoodStart k K u r D w Z → 0 < w →
      ∀ σ : ℝ, |σ| = 1 →
      let m := ∫ ω, (Z ω:ℝ) ∂X.law
      let F := fun ω => Real.exp (t*(σ*((Z ω:ℝ)-m)/w))
      Integrable F X.law ∧ (∫ ω, F ω ∂X.law) ≤ Real.exp (t*(k/8)) := by
  let C := choiceExpConstant k K 2
  let t := min (k/4) ((k/8)/(C+K))
  have hC := add_pos (choiceExpConstant_pos k K 2) hK
  have ht : 0 < t := lt_min (by positivity) (div_pos (by positivity) hC)
  have hu : t ≤ k/4 := min_le_left _ _
  have htc : t*C ≤ k/8 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hK.le) ht.le).trans
      ((le_div_iff₀ hC).mp (min_le_right _ _))
  refine ⟨t,ht,?_⟩
  intro Ω _ X u r D w Z hg hw σ hσ
  let m := ∫ ω, (Z ω:ℝ) ∂X.law
  let f (ω : Ω) := σ*((Z ω:ℝ)-m)/w
  have hi : Integrable f X.law :=
    ((hg.1.sub (integrable_const m)).const_mul σ).div_const w
  have hm : (∫ ω, f ω ∂X.law) = 0 := by
    unfold f
    rw [integral_div,integral_const_mul,integral_sub hg.1 (integrable_const m),
      integral_const,probReal_univ,one_smul]
    unfold m
    rw [sub_self,mul_zero,zero_div]
  have hb (z : ℝ) (hz : 1 ≤ z) :
      X.law.real {ω | z < |f ω|} ≤ K * Real.exp (-k*z) := by
    refine (measureReal_mono ?_).trans
      ((le_add_of_nonneg_right measureReal_nonneg).trans (hg.2.2 z hz))
    intro ω hω
    change z < |σ*((Z ω:ℝ)-m)/w| at hω
    rw [abs_div,abs_mul,hσ,one_mul,abs_of_pos hw] at hω
    exact (lt_div_iff₀ hw).mp hω
  obtain ⟨hi',hb'⟩ := choice_exp_centre hi hm hk ht.le hu hb
  refine ⟨hi',hb'.trans (Real.exp_le_exp.mpr ?_)⟩
  rw [sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left htc ht.le

end TetrominoDeposition.Ages.Diagram
