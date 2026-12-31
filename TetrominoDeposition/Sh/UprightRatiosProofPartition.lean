/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Separate the next slab
from all earlier records and sum the change penalties. Adapted from Cell.PhysicalStrictDrop
modules Interface and Partition.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofData

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Drop

open Cell Endgame Function Cell.PhysicalStrictDrop
open scoped ENNReal

def Loss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (N : Ω → Counts)
    (G : Reader) (θ δ : ℝ) : Prop :=
  ∀ (w : Time) (z : ℝ),
    (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * G w z (N ω, Upright.M))) ∂P) ≤
      ENNReal.ofReal (1 - δ / 2)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}
  {G : Reader} {t : Time} {v b ζ p l θ δ : ℝ}

/-- Only the current factor uses launches after j*t. All earlier records,
including all deterministic choices of the next change, use launches up to j*t. -/
lemma partition_indep (hm : Clocks P N) (hg : Reads G t v b ζ p l)
    (θ : ℝ) (j : ℕ) (z : ℝ) :
    let X := recordOf N (fun _ => Upright.M)
    IndepFun (factor G (j*t) θ z ∘ X) (earlier G t b θ l ζ j z ∘ X) P := by
  have hi := (record_indep hm (j*t)).symm
  refine (hi.comp (factor_meas hg 0 θ z) (earlier_meas hg θ j z)).congr ?_ ?_
  · filter_upwards [search_event hm] with ω hw
    simp only [comp_apply,recordOf,factor,hg.future (j*t) z (N ω) _ hw.1]
  · filter_upwards [hm.2.1] with ω hreg
    have hn : ∀ i, Monotone (N ω i) := fun i => (hreg i).2.1
    simp only [comp_apply,recordOf,earlier,
      fun y => partition_stopped hg θ hn Upright.M j y le_rfl]

omit [IsProbabilityMeasure P] in
/-- Tonelli for the countable choice of the first change. -/
lemma earlier_bound (hm : Clocks P N) (hg : Reads G t v b ζ p l)
    (j : ℕ) (z : ℝ) {K : ℝ≥0∞}
    (h : ∀ y, (∫⁻ ω, partition G t b θ l ζ (N ω, Upright.M) j y ∂P) ≤ K) :
    (∫⁻ ω, earlier G t b θ l ζ j z (N ω, Upright.M) ∂P) ≤
      (∑' i : ℤ, penalty θ l ζ i) * K := by
  have mf (y : ℝ) : Measurable (fun ω => partition G t b θ l ζ (N ω, Upright.M) j y) :=
    (partition_meas hg θ j y).comp (hm.1.prodMk (measurable_const (a := Upright.M)))
  unfold earlier
  rw [lintegral_tsum (fun i : ℤ =>
    ((mf (z + (1 + ζ * i) * b ^ 2)).const_mul (penalty θ l ζ i)).aemeasurable),
    ← ENNReal.tsum_mul_right]
  apply tsum_le_tsum
  intro i
  dsimp only
  rw [lintegral_const_mul _ (mf _)]
  exact mul_le_mul_right (h _) _

lemma partition_bound (hm : Clocks P N) (hg : Reads G t v b ζ p l)
    (hL : Loss P N G θ δ) (j : ℕ) (z : ℝ) :
    (∫⁻ ω, partition G t b θ l ζ (N ω, Upright.M) j z ∂P) ≤ rate θ δ l ζ ^ j := by
  induction j generalizing z with
  | zero => simp [partition]
  | succ j ih =>
    let X := recordOf N (fun _ => Upright.M)
    have mX : Measurable X := record_meas (bar_inputs hm)
    have he := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      ((factor_meas hg (j*t) θ z).comp mX) ((earlier_meas hg θ j z).comp mX)
      (partition_indep hm hg θ j z)
    rw [pow_succ',rate,mul_assoc]
    exact he.le.trans (mul_le_mul' (hL (j*t) z) (earlier_bound hm hg j z ih))

end Drop

end TetrominoDeposition.Sh.Upright.Ratios
