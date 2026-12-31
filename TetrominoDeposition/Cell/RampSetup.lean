/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampShift
public import TetrominoDeposition.Cell.ScorePowerTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {T t s d l : Time} {i j : ℕ} {k : ℤ} {b : Bool}
  {v B : ℝ → ℝ} {F G U V : Ω → ℝ} {E : Set Ω}
  {a w h X e c D q r g m z x y p ε δ Z A C L R S W π Y : ℝ}

lemma base_eventually (D : ℝ) : ∀ᶠ X : ℝ in atTop, D ≤ base X := by
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (D/Real.log 2)] with X hx
  rw [base,Real.rpow_def_of_pos (by norm_num)]
  have hh := (div_le_iff₀ hp).mp hx
  exact le_trans (by linarith only [hh]) (Real.add_one_le_exp (Real.log 2*X))

lemma chosen_facts (hs : TailSource P F m q r S)
    (hl : rampLevel P F B b m z q r A (Real.exp 8) S)
    (hq : 100 ≤ q) (hr : 1 ≤ r) (hS : 0 < S) (hD : 1 ≤ D) :
    Selection P F b m z q r S ∧ rampLevel P F B b m z q r A (rampCost D) S ∧
    rampMoment P (rampTail b m z q ∘ F) z q (r^(-q)) (rampCost D) S := by
  have hu := hl.2.2.2.2.2 1 (by constructor <;> norm_num)
  simp only [Nat.cast_one] at hu
  have hc := (ramp_cost hD).2.2.1
  have he : Real.exp 8 ≤ rampCost D := by linarith [ramp_exp]
  have hr' := zero_lt_one.trans_le hr
  refine ⟨⟨hs,hq,hl.1,hr,hS,hu⟩,?_,chosen_moment hs hl hr (by linarith) hc⟩
  exact ⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2.1,fun i hi =>
    (hl.2.2.2.2.2 i hi).trans (mul_le_mul_of_nonneg_right he (by positivity))⟩

end Chord

end TetrominoDeposition.Cell
