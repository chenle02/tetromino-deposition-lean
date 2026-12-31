/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.RestrictedSquare
public import TetrominoDeposition.Cell.RampFloor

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
lemma Thin.dominate (hs : Thin P F π q S) (hg : AEMeasurable G P)
    (hd : ∀ ω, |G ω| ≤ |F ω|) : Thin P G π q S := by
  have hh : MemLp G 2 P := hs.square.of_le hg.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hd ω)
  refine ⟨hh,fun E => le_trans ?_ (hs.bound E)⟩
  apply integral_mono hh.integrable_sq.restrict hs.square.integrable_sq.restrict
  intro ω
  exact sq_le_sq.mpr (hd ω)

lemma TailSource.ramp (hs : TailSource P F m q r S)
    (b : Bool) (hz : 0 < z) (hq : 8 ≤ q) :
    Thin P (rampTail b m z q ∘ F) (r^(-q)) q S :=
  hs.thin.dominate ((ramp_meas b m z q).comp_aemeasurable hs.meas)
    (fun ω => ramp_dom b m (F ω) hz hq)

structure RareRamp (P : Measure Ω) (G : Ω → ℝ) (π q S : ℝ) : Prop where
  thin : Thin P G π q S
  support : P.real (rampActive G) ≤ Real.exp 8 * π

variable {F' : Ω' → ℝ}

omit [IsProbabilityMeasure P] in
lemma copy_ramp (hs : TailSource P F m q r S) (he : IdentDistrib F' F Q P)
    (hz : 0 < z) (hq : 8 ≤ q)
    (h : sideMass P F b m ((1-1/q)*z) ≤ Real.exp 8*r^(-q)) :
    RareRamp Q (rampTail b m z q ∘ F') (r^(-q)) q S := by
  refine ⟨(hs.copy he).ramp b hz hq,(active_bound Q F' b m z q).trans ?_⟩
  have hm : Measurable (fromMedian b m) := by
    cases b <;> unfold fromMedian <;> simp <;> fun_prop
  have hh := he.measure_mem_eq (measurableSet_lt
    (measurable_const (a:=(1-1/q)*z)) hm)
  exact (congrArg ENNReal.toReal hh).trans_le h

end Chord

end TetrominoDeposition.Cell
