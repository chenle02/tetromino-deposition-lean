/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.HalfVariance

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

lemma ramp_floor (hf : AEMeasurable F P) (hz : 0 < z) (hq : 8 ≤ q)
    (hg : MemLp (rampTail b m z q ∘ F) 2 P)
    (hh : 1/2 ≤ P.real {ω | (rampTail b m z q ∘ F) ω = 0})
    (he : sideMass P F b m z = π) :
    π*z^2/(2*q^2) ≤ variance (rampTail b m z q ∘ F) P := by
  let E := {ω | z < fromMedian b m (F ω)}
  have hn : NullMeasurableSet E P := by
    have hs : Measurable (fromMedian b m) := by
      cases b <;> unfold fromMedian <;> simp <;> fun_prop
    exact nullMeasurableSet_lt aemeasurable_const (hs.comp_aemeasurable hf)
  have hi : Integrable (E.indicator fun _ => (z/q)^2) P :=
    (integrable_const _).indicator₀ hn
  have h : (∫ ω, E.indicator (fun _ => (z/q)^2) ω ∂P) ≤
      ∫ ω, ((rampTail b m z q ∘ F) ω)^2 ∂P := by
    apply integral_mono hi hg.integrable_sq
    intro ω
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω]
      exact ramp_from_level hz hq hω
    rw [indicator_of_notMem hω]
    exact sq_nonneg _
  change P.real E = π at he
  rw [integral_indicator₀ hn,setIntegral_const,smul_eq_mul,he] at h
  refine le_trans ?_ (half_variance hg hh)
  rw [show π*z^2/(2*q^2) = π*(z/q)^2/2 by rw [div_pow]; ring]
  exact div_le_div_of_nonneg_right h (by norm_num)

end Chord

end TetrominoDeposition.Cell
