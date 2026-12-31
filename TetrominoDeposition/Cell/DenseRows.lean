/-
Le Chen. Revealing independent strips from the left. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FiniteRows

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology symmDiff

variable {μ : Measure Catalogue} [IsProbabilityMeasure μ]
  {X Y Z : Catalogue → ℝ} {B C : ℝ} {S T : Set ℤ} {i j z : ℤ} {W : ℕ}

lemma dense_row_indicators (μ : Measure Catalogue) [IsProbabilityMeasure μ]
    (c : ℝ) {A : Set Catalogue} (ha : MeasurableSet A)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Y, eLpNorm (Y - A.indicator fun _ => c) 2 μ ≤ ε ∧ finiteRows μ Y := by
  obtain ⟨η,hη,h⟩ := exists_eLpNorm_indicator_le (μ:=μ) (p:=2) (by norm_num) c hε
  obtain ⟨J,V,hV,hj⟩ := row_cylinder (μ:=μ) ha (ε:=η) (by exact_mod_cast hη)
  have ht := packRows_meas (hV.cylinder J)
  refine ⟨_,?_,cylinder_finite μ J hV c⟩
  rw [eLpNorm_indicator_sub_indicator _ ht.nullMeasurableSet ha.nullMeasurableSet]
  exact h _ hj.le (ht.symmDiff ha).nullMeasurableSet

lemma dense_rows (hx : MemLp X 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, ∃ hy : MemLp Y 2 μ, (∃ J : Finset ℤ, seesRows J Y) ∧
      dist (hx.toLp X) (hy.toLp Y) ≤ ε := by
  obtain ⟨Y,he,hy,hJ⟩ := MemLp.induction_dense (p:=2) (μ:=μ) (by norm_num)
    (finiteRows μ) (fun c _ ha _ _ he => dense_row_indicators μ c ha he)
    (fun _ _ => finiteRows_add) hx (ENNReal.ofReal_pos.mpr hε).ne'
  refine ⟨Y,hy,hJ,?_⟩
  rw [dist_eq_norm,← MemLp.toLp_sub,Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hε.le)

end Chord

end TetrominoDeposition.Cell
