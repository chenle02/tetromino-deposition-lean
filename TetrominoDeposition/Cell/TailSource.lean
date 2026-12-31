/-
Le Chen. Selecting a tail about a median and comparing its ramps. Book, Chapter 14. Fixed
positive fraction in physical time.
-/
module

public import TetrominoDeposition.Cell.TailFact
public import TetrominoDeposition.Cell.SmallSetMomentClosure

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

structure TailSource (P : Measure Ω) (F : Ω → ℝ) (m q r S : ℝ) : Prop where
  meas : AEMeasurable F P
  median : isMedian P F m
  context : ∃ (H : TailParameters) (v : ℝ → ℝ) (a w s c : ℝ),
    H.Valid ∧ ConvexOn ℝ univ v ∧ (∀ x, v (-x) = v x) ∧ |w| < a ∧ 1 ≤ s ∧
    8 ≤ q ∧ 1 ≤ r ∧ S = heightScale H v a w s r ∧
    admits P (fun ω => F ω-c) H v a w s q

variable {F' : Ω' → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
lemma TailSource.copy (hs : TailSource P F m q r S) (he : IdentDistrib F' F Q P) :
    TailSource Q F' m q r S := by
  obtain ⟨H,v,a,w,s,c,hH,hv,hf,hw,ht,hq,hr,hS,h₁⟩ := hs.context
  refine ⟨he.aemeasurable_fst,⟨?_,?_⟩,H,v,a,w,s,c,hH,hv,hf,hw,ht,hq,hr,hS,?_⟩
  · exact hs.median.1.trans_eq (congrArg ENNReal.toReal
      (he.measure_mem_eq (measurableSet_Iic (a:=m)))).symm
  · exact hs.median.2.trans_eq (congrArg ENNReal.toReal
      (he.measure_mem_eq (measurableSet_Ici (a:=m)))).symm
  intro x hx
  have hu : MeasurableSet {y : ℝ | x < |y-c|} :=
    measurableSet_lt measurable_const (by fun_prop)
  exact (congrArg ENNReal.toReal (he.measure_mem_eq hu)).trans_le (h₁ x hx)

end Chord

end TetrominoDeposition.Cell
