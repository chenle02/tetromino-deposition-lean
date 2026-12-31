/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.RadiusShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {u v : ℝ} {z : ℤ} {s t : Time} {w : Window} {k : ℕ}

omit [IsProbabilityMeasure μ] in
lemma radius_mean (h : Inputs μ P N M) (w : Window) (y : ℤ) :
    let R := fun ω => (inputRadius w y (N ω,M ω) : ℝ)
    Integrable R P ∧ (∫ ω, R ω ∂P) ≤ 96 * Real.exp 1 * ((w.val.2:ℝ) - w.val.1) := by
  have hm : Measurable (fun ω => (inputRadius w y (N ω,M ω) : ℝ)) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((inputRadius_meas w y).comp (h.1.1.prodMk h.2.1))
  obtain ⟨hi,_,hb⟩ := depth_domination (N:=N) h.1 y w .output (c:=1) zero_le_one
    hm.aemeasurable (by
      filter_upwards [search_event h.1] with ω hw
      refine ⟨by positivity,?_⟩
      rw [mul_one]
      exact_mod_cast (radius_spec hw.1 hw.2 w y (M ω)).2)
  exact ⟨hi,by simpa using hb⟩

def afterPad (N : Ω → Counts) (M : Ω → Marks) (k : ℕ) (s t : Time) (ω : Ω) :=
  padding k (initialWindow t) (resumeAt s (N ω,M ω))

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma afterPad_meas (h : Inputs μ P N M) (k : ℕ) (s t : Time) :
    Measurable (afterPad N M k s t) :=
  (padding_meas _ _).comp ((resume_meas s).comp (h.1.1.prodMk h.2.1))

lemma afterPad_mean (h : Inputs μ P N M) (k : ℕ) (s t : Time) :
    let R := fun ω => (afterPad N M k s t ω : ℝ)
    Integrable R P ∧ (∫ ω, R ω ∂P) ≤ 192 * Real.exp 1 * t := by
  have hh := (split_records h s).2.comp
    ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp
      ((padding_meas k (initialWindow t)).comp measurable_fst))
  obtain ⟨hl,el⟩ := radius_mean h (initialWindow t) (-(k:ℤ))
  obtain ⟨hr,er⟩ := radius_mean h (initialWindow t) k
  refine ⟨hh.integrable_iff.mpr ?_,hh.integral_eq.trans_le ?_⟩
  · simp only [comp_def,sampleRecord,padding,Nat.cast_add]
    exact hl.add hr
  · simp only [comp_def,sampleRecord,padding,Nat.cast_add,integral_add hl hr]
    simp only [initialWindow,NNReal.coe_zero,sub_zero] at el er ⊢
    linarith

end TetrominoDeposition.Cell
