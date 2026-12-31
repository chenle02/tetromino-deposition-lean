/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.LossDifference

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

def escaped (F : Ω → ℝ) (Z : ℝ) := {ω | Z < |F ω|}

omit [IsProbabilityMeasure P] in
lemma escaped_null (hf : MemLp F 2 P) (Z : ℝ) : NullMeasurableSet (escaped F Z) P :=
  nullMeasurableSet_lt aemeasurable_const ((show Measurable (fun x : ℝ => |x|) by fun_prop).comp_aemeasurable hf.aemeasurable)

lemma cap_support (hf : MemLp F 2 P) (he : NullMeasurableSet E P)
    (h : ∀ ω, ω ∉ E → F ω = 0) (Z : ℝ) :
    (∫ ω, F ω^2 ∂P) ≤ P.real E * Z^2 + ∫ ω in escaped F Z, F ω^2 ∂P := by
  have hu := escaped_null hf Z
  have ht := hf.integrable_sq.indicator₀ hu
  have hi : Integrable (E.indicator fun _ => Z^2) P := (integrable_const _).indicator₀ he
  rw [← smul_eq_mul,← setIntegral_const,← integral_indicator₀ he,
    ← integral_indicator₀ hu,← integral_add hi ht]
  apply integral_mono hf.integrable_sq (hi.add ht)
  intro ω
  simp only [Pi.add_apply]
  by_cases hb : ω ∈ escaped F Z
  · rw [indicator_of_mem hb]
    exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => sq_nonneg _) _)
  rw [indicator_of_notMem hb,add_zero]
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω]
    exact sq_le_sq.mpr ((le_of_not_gt hb : |F ω| ≤ Z).trans (le_abs_self _))
  rw [indicator_of_notMem hω,h ω hω]
  norm_num

lemma cap_first (hf : MemLp F 2 P) (hZ : 0 ≤ Z) :
    (∫ ω, F ω^2 ∂P) ≤ Z*(∫ ω, |F ω| ∂P)+(∫ ω in escaped F Z, F ω^2 ∂P) := by
  have hu := escaped_null hf Z
  have ht := hf.integrable_sq.indicator₀ hu
  have hi := (hf.integrable one_le_two).abs.const_mul Z
  rw [← integral_const_mul,← integral_indicator₀ hu,← integral_add hi ht]
  apply integral_mono hf.integrable_sq (hi.add ht)
  intro ω
  simp only [Pi.add_apply]
  by_cases hb : ω ∈ escaped F Z
  · rw [indicator_of_mem hb]
    exact le_add_of_nonneg_left (by positivity)
  rw [indicator_of_notMem hb,add_zero,← sq_abs, sq]
  exact mul_le_mul_of_nonneg_right (le_of_not_gt hb) (abs_nonneg _)

end Chord

end TetrominoDeposition.Cell
