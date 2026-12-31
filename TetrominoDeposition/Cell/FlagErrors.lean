/-
Le Chen. Clipping, averaging translated children and testing the parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.ThresholdTest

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
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {a w x y m z q p c A B C S R H Y π D₀ : ℝ}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

variable {F₀ : Ω → ℝ} {Y₀ : Ω × Ω → ℝ}

def missedFlag (P : Measure Ω) (F : Ω → ℝ) (Y : Ω × Ω → ℝ) (b : Bool) (m z q : ℝ) :=
  {ω | rampTail b m z q (F ω) ≠ 0 ∧ parentFlag P Y b m z q ω = 0}

def falseFlag (P : Measure Ω) (F : Ω → ℝ) (Y : Ω × Ω → ℝ) (b : Bool) (m z q : ℝ) :=
  {ω | parentFlag P Y b m z q ω = 1 ∧ fromMedian b m (F ω) ≤ (1-3/q)*z}

lemma flag_meas (hy : IdentDistrib Y₀ F₀ (P.prod P) P) (b : Bool) (m z q : ℝ) :
    NullMeasurableSet (missedFlag P F₀ Y₀ b m z q) P ∧
    NullMeasurableSet (falseFlag P F₀ Y₀ b m z q) P := by
  have hh := (parent_flag_mem hy.aemeasurable_fst b m z q).aemeasurable
  have hf := hy.aemeasurable_snd
  exact ⟨(active_null ((ramp_meas b m z q).comp_aemeasurable hf)).inter
    (hh.nullMeasurable (measurableSet_singleton 0)),
    (hh.nullMeasurable (measurableSet_singleton 1)).inter
      (nullMeasurableSet_le ((side_measurable b m).comp_aemeasurable hf) aemeasurable_const)⟩

lemma gap_meas (hy : IdentDistrib Y₀ F₀ (P.prod P) P) (H : ℝ) :
    NullMeasurableSet (gapEvent F₀ Y₀ H) (P.prod P) := by
  have hf : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have h := hy.aemeasurable_snd.comp_quasiMeasurePreserving hf.quasiMeasurePreserving
  exact nullMeasurableSet_lt aemeasurable_const (by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,Function.comp_apply] using
      (h.sub hy.aemeasurable_fst).norm)

end Chord

end TetrominoDeposition.Cell
