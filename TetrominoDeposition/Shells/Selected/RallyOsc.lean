/-
Le Chen. One event controls the unpriced field on the entire starting band. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Selected.Heights
public import TetrominoDeposition.Cell.ScoreMGF
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [IsProbabilityMeasure R]
  {f : Ω → AxisZ} {G : ℤ → AxisZ → ℝ} {C A B : ℝ}

lemma oscillation (hf : Measurable f) (ho : Oscillation (R.map f) G C)
    (hc : 1 ≤ C) (ha : 1 ≤ A) (hb : 0 < B) :
    B * R.real {ω | ¬ ∀ x ∈ siteWindow 0 (A^2), |G x (f ω) - G 0 (f ω)| ≤ B/4} ≤
      8*C*A := by
  have hp := pow_pos (zero_lt_one.trans_le ha) 2
  have hm := Nat.one_le_ceil_iff.mpr hp
  obtain ⟨Z,hi,hz,he⟩ := ho 0 _ hm
  have he' := ae_of_ae_map hf.aemeasurable he
  have hs : Real.sqrt (⌈A^2⌉₊:ℝ) ≤ 2*A := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith,by nlinarith [Nat.ceil_lt_add_one hp.le]⟩
  have hn : 0 ≤ᵐ[R] Z ∘ f := by
    filter_upwards [he'] with ω hw
    exact (abs_nonneg _).trans (hw 0 (by simp [siteWindow]))
  have hu := mul_meas_ge_le_integral_of_nonneg hn (hi.comp_measurable hf) (B/4)
  have hu' := hu.trans ((integral_map hf.aemeasurable hi.aestronglyMeasurable).symm.trans_le
    (hz.trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans hc))))
  refine (mul_le_mul_of_nonneg_left (Cell.real_event_le (r :=
    {ω | B/4 ≤ (Z ∘ f) ω}) ?_) hb.le).trans (by linarith only [hu'])
  filter_upwards [he'] with ω hw
  intro hbad
  by_contra hlo
  apply hbad
  intro x hx
  have hsub : x ∈ siteWindow (0:ℤ) (⌈A^2⌉₊:ℝ) := by
    rw [Int.cast_zero]
    exact (show |(x:ℝ)-0| ≤ A^2 from hx).trans (Nat.le_ceil _)
  exact (hw x hsub).trans (not_le.mp hlo).le

end Rally

end TetrominoDeposition.Shells.Selected
