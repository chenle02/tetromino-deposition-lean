/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.ScoreCap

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

omit [IsProbabilityMeasure P] in
lemma ramp_pair_identity (hf : Integrable F P) (he : IdentDistrib G F P P) :
    (∫ ω, |F ω-G ω| ∂P) =
      2*((∫ ω, max (F ω) (G ω) ∂P)-(∫ ω, F ω ∂P)) := by
  have hg := he.symm.integrable_snd hf
  have hm : Integrable (fun ω => max (F ω) (G ω)) P := hf.sup hg
  have h : (fun ω => |F ω-G ω|) = fun ω => 2*max (F ω) (G ω)-F ω-G ω := by
    ext ω
    rcases le_total (F ω) (G ω) with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  have h₁ : Integrable (fun ω => 2*max (F ω) (G ω)-F ω) P := (hm.const_mul 2).sub hf
  rw [h,integral_sub h₁ hg,integral_sub (hm.const_mul 2) hf,
    integral_const_mul,he.integral_eq]
  ring

omit [IsProbabilityMeasure P] in
lemma triple_support (hf : RareRamp P F π q S) (hg : RareRamp P G π q S)
    (hu : RareRamp P U π q S) :
    P.real (rampActive F ∪ rampActive G ∪ rampActive U) ≤ 3*Real.exp 8*π := by
  have h := (measureReal_union_le (μ:=P) (rampActive F) (rampActive G)).trans
    (add_le_add hf.support hg.support)
  exact (measureReal_union_le _ _).trans ((add_le_add h hu.support).trans_eq (by ring))

end Chord

end TetrominoDeposition.Cell
