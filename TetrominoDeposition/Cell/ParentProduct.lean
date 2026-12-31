/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ShiftLengths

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

lemma root_slide (hA : 1 ≤ A) (hd : (d:ℝ)*A^1200 = (s:ℝ)) (T : Time) :
    Real.sqrt ((d:ℝ)/T)*A^600 = Real.sqrt ((s:ℝ)/T) := by
  have ha := zero_lt_one.trans_le hA
  have he : (d:ℝ)/T*(A^600)^2 = (s:ℝ)/T := by
    rw [← pow_mul,div_mul_eq_mul_div,show 600*2 = (1200:ℕ) by decide,hd]
  rw [← he,Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]

variable {Y₀ : Time → ℝ}

lemma parent_product (hc : RampScales T R Y₀) (hA : 1 ≤ A)
    (hs : (T:ℝ)/R ≤ (s:ℝ)) (hd : (T:ℝ)/R ≤ (d:ℝ))
    (hst : s ≤ T) (hdt : d ≤ T) (he : (d:ℝ)*A^1200 = (s:ℝ))
    (hj : (j:Time)*s = T) :
    (j:ℝ)*Y₀ s*Y₀ d*A^600 ≤ 4*(Y₀ T)^2 := by
  have h₁ := hc.piece s hs hst
  have h₂ := hc.piece d hd hdt
  have h₃ := hc.main
  have ha := zero_lt_one.trans_le hA
  have h₄ := h₁.1
  have h₅ := h₂.1
  calc
    _ ≤ (j:ℝ)*(2*Real.sqrt ((s:ℝ)/T)*Y₀ T)*(2*Real.sqrt ((d:ℝ)/T)*Y₀ T)*A^600 := by
      gcongr
      · exact h₁.2.2
      · exact h₂.2.2
    _ = 4*(Y₀ T)^2*((j:ℝ)*Real.sqrt ((s:ℝ)/T)*
        (Real.sqrt ((d:ℝ)/T)*A^600)) := by ring
    _ = _ := by rw [root_slide hA he,ratio_root hc.time hj,mul_one]

end Chord

end TetrominoDeposition.Cell
