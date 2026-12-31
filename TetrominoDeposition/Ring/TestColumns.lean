/-
Le Chen. Centred tests of independent anchors on all columns. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.Projection
public import TetrominoDeposition.Ring.DeleteRank
public import TetrominoDeposition.Ring.StationaryStep
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} [NeZero L] {μ : Measure Mark} [IsProbabilityMeasure μ]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → Stream L}

abbrev ColumnTest (L : ℕ) := ZMod L → Surface L

def CenteredTest (φ : ColumnTest L) : Prop :=
  (∀ a, ∑ x, φ a x = 0) ∧ (∀ x, ∑ a, φ a x = 0)

def tested (Z : Ω → Stream L) (j : ℕ) (φ : ColumnTest L) (ω : Ω) :=
  φ (Z ω j).1

def centeredHeight (Z : Ω → Stream L) (n : ℕ) (ω : Ω) (x : ZMod L) :=
  height (Z ω) n x - mean (height (Z ω) n)

omit [IsProbabilityMeasure P] in
lemma test_l2 (h : IID P (letterLaw L μ) Z) (j : ℕ) (φ : ColumnTest L) :
    L2Columns P (tested Z j φ) := by
  intro x
  have hf : MemLp (fun a => φ a x) 2 (uniformOn (univ : Set (ZMod L))) :=
    (memLp_two_iff_integrable_sq (measurable_of_countable _).aestronglyMeasurable).mpr
      Integrable.of_finite
  exact (h.anchors.2.2 j).memLp_comp hf

omit [IsProbabilityMeasure P] in
lemma test_zero (h : IID P (letterLaw L μ) Z) (j : ℕ) {φ : ColumnTest L}
    (hc : CenteredTest φ) (x : ZMod L) :
    (∫ ω, tested Z j φ ω x ∂P) = 0 := by
  let f := fun a => φ a x
  have hf : Integrable f (uniformOn (univ : Set (ZMod L))) := Integrable.of_finite
  refine ((h.anchors.2.2 j).integral_comp hf.aestronglyMeasurable).trans ?_
  rw [integral_fintype hf]
  simp only [measureReal_def,uniformOn_univ,Measure.count_singleton,ZMod.card,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_natCast,smul_eq_mul,f,← Finset.mul_sum,hc.2 x,mul_zero]

omit [IsProbabilityMeasure P] in
lemma test_indep_zero (h : IID P (letterLaw L μ) Z) {j : ℕ} {Y : Ω → Surface L}
    (hy : L2Columns P Y) (hi : IndepFun (fun ω => Z ω j) Y P)
    {φ : ColumnTest L} (hc : CenteredTest φ) : dotMean P Y (tested Z j φ) = 0 := by
  have ht := test_l2 h j φ
  rw [dotMean_sum hy ht]
  refine Finset.sum_eq_zero fun x _ => ?_
  have hu : IndepFun (fun ω => Y ω x) (fun ω => tested Z j φ ω x) P :=
    hi.symm.comp (measurable_pi_apply x) (measurable_of_countable (fun a : Letter L => φ a.1 x))
  rw [hu.integral_fun_mul_eq_mul_integral (hy x).aestronglyMeasurable
    (ht x).aestronglyMeasurable,test_zero h j hc x,mul_zero]

omit [IsProbabilityMeasure P] in
lemma test_orthogonal (h : IID P (letterLaw L μ) Z) {i j : ℕ} (hij : i ≠ j)
    (φ : ColumnTest L) {ψ : ColumnTest L} (hc : CenteredTest ψ) :
    dotMean P (tested Z i φ) (tested Z j ψ) = 0 :=
  test_indep_zero h (test_l2 h i φ)
    ((h.2.1.indepFun hij.symm).comp measurable_id
      (measurable_of_countable (fun a : Letter L => φ a.1))) hc

end TetrominoDeposition.Ring
