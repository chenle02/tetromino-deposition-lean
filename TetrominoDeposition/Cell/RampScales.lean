/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RampSecond
public import TetrominoDeposition.Cell.WindowFrame
public import TetrominoDeposition.Cell.TimeRatios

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

structure RampScales (T : Time) (R : ℝ) (Y : Time → ℝ) : Prop where
  time : 0 < (T:ℝ)
  main : 0 < Y T
  piece : ∀ t : Time, (T:ℝ)/R ≤ (t:ℝ) → t ≤ T →
    0 < Y t ∧ Y T ≤ R*Y t ∧ Y t ≤ 2*Real.sqrt ((t:ℝ)/T)*Y T

lemma ramp_scales {K ζ : ℝ} (hv : ConvexOn ℝ univ v) (hf : ∀ x, v (-x) = v x)
    (hX : 2040000 ≤ X) (hK : 1 ≤ K) (hz : 0 < ζ) (hz' : ζ ≤ 1)
    (ht : RangeCutoff v a (periodRatio X) T)
    (hu : Relevant (powers X K ζ) v a w T r) :
    RampScales T (periodRatio X) (fun t => heightScale (powers X K ζ) v a w t r) := by
  let R := periodRatio X
  let H := powers X K ζ
  let Y := fun t : Time => heightScale H v a w t r
  have ho := range_order hX hK hz hz'
  have hp := zero_lt_one.trans_le ht.time
  have hT := zero_lt_one.trans_le (scale_solution ho.valid hv hf hu.1 ht.time hu.2.2.1).1
  refine ⟨hp,hT,?_⟩
  intro t hl ht'
  have he : (t:ℝ) ≤ T := by exact_mod_cast ht'
  have hm := (numericalScales X K ζ (by linarith) hK hz hz' v hv hf a w T hu.1
    ht.time ht.tiny r hu.2.2.1).1 t ⟨hl,by linarith⟩
  have hy := zero_lt_one.trans_le (scale_solution ho.valid hv hf hu.1 hm.1 hu.2.2.1).1
  refine ⟨hy,?_,(div_le_iff₀ hT).mp (by rw [Real.sqrt_eq_rpow];exact hm.2.2)⟩
  have h := (envelope_ratios ho.valid hv hf hu.1 hm.1 hu.2.2.1 he).2.2
  have hR : 0 < R := zero_lt_one.trans_le ho.period
  have hc : 1/R ≤ (t:ℝ)/T := by
    rw [div_le_div_iff₀ hR hp,one_mul]
    exact (div_le_iff₀ hR).mp hl
  have hd : 1/R ≤ Y t/Y T := hc.trans (h.1.trans h.2)
  rw [div_le_div_iff₀ hR hT,one_mul,mul_comm] at hd
  exact hd

end Chord

end TetrominoDeposition.Cell
