/-
Le Chen. Sum the exchanged tests over occupied patterns. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.FreshProduct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter (slab)

open Cell (AxisZ Tag RecordZ ClockField storeField stored clocksOf insertAt)
open Graphical (Time Counts)
variable {n : ℕ} {D : Fin n → Finset ℤ} {a t L u : ℝ} {z : Tag}
  {X Y : AxisZ} {x y f : RecordZ} {Z : ClockField} {E B : Set AxisZ}

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {β : Ω → Cell.Bits} {α : unitInterval}

open scoped ENNReal
variable {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ} {right : Bool}
  {T v : ℝ} {A F : Set AxisZ} {J : Test}

def Alternate (a L : ℝ) (A E : Set AxisZ) (C : (Fin n → Finset ℤ) → Set AxisZ) :=
  ⋃ i, Changed (swapBand a L i) (A ∩ C i) E

lemma alternate_meas (a L : ℝ) (hA : MeasurableSet A) (hE : MeasurableSet E)
    {C : (Fin n → Finset ℤ) → Set AxisZ} (hc : ∀ i, MeasurableSet (C i)) :
    MeasurableSet (Alternate a L A E C) :=
  MeasurableSet.iUnion fun i => changed_meas (swapBand_meas a L i) (hA.inter (hc i)) hE

lemma alternate_bound (h : MarkedClocks α P N β) (cut : ∀ X, RegularAxis X → Cutting X)
    (ha : 0 ≤ a) (hT : a+t ≤ T) (hL : 0 ≤ L) (ht : (n:ℝ)*L = t)
    (hf : J.fits a t) (hE : Reads (fun X => ∃ p, J.passes v a t X p) E)
    (hA : Observed T a t site r right A) {C : (Fin n → Finset ℤ) → Set AxisZ}
    (hc : ∀ i, Reads (Draw T a L site r right i) (C i)) :
    let Q := P.map (stored N β)
    let μ := Q.prod Q
    (μ.prod Q) (Alternate a L A E C) ≤ μ A * μ E := by
  dsimp only
  unfold Alternate
  refine (measure_iUnion_le _).trans ((tsum_le_tsum fun i =>
    fresh_product h ha hL (hA.1.inter (hc i).1)
      (trace_decreases cut hL ht hA (hc i)) hE.1
      (passing_positive ha hE) (passing_rises cut hf hE)).trans ?_)
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (draw_sum h ha hT hL ht hc hA.1) bot_le

end TetrominoDeposition.Shells.Selected
