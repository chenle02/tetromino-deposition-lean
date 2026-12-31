/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampHalf
public import Mathlib.Probability.Moments.Variance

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

lemma mean_half_square (hg : MemLp G 2 P) (hh : P.real (rampActive G) ≤ 1/2) :
    2*(∫ ω, G ω ∂P)^2 ≤ ∫ ω, G ω^2 ∂P := by
  let u := ∫ ω, G ω ∂P
  have he := active_null hg.aemeasurable
  have hi : Integrable ((rampActive G).indicator fun _ => 4*u^2) P :=
    (integrable_const _).indicator₀ he
  have h : (∫ ω, 4*u*G ω ∂P) ≤
      ∫ ω, G ω^2+(rampActive G).indicator (fun _ => 4*u^2) ω ∂P := by
    apply integral_mono ((hg.integrable one_le_two).const_mul _) (hg.integrable_sq.add hi)
    intro ω
    simp only [Pi.add_apply]
    by_cases h : ω ∈ rampActive G
    · rw [indicator_of_mem h]
      nlinarith [sq_nonneg (G ω-2*u)]
    rw [indicator_of_notMem h]
    simp [show G ω = 0 from not_ne_iff.mp h]
  rw [integral_const_mul,integral_add hg.integrable_sq hi,integral_indicator₀ he,
    setIntegral_const,smul_eq_mul] at h
  have h₁ := mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 4*u^2)
  unfold u at h h₁
  linarith only [h,h₁]

lemma half_variance (hg : MemLp G 2 P) (hh : 1/2 ≤ P.real {ω | G ω = 0}) :
    (∫ ω, G ω^2 ∂P)/2 ≤ variance G P := by
  have hm := mean_half_square hg (active_half hg.aemeasurable hh)
  rw [variance_eq_sub hg]
  change _ ≤ (∫ ω, G ω^2 ∂P)-(∫ ω, G ω ∂P)^2
  linarith

end Chord

end TetrominoDeposition.Cell
