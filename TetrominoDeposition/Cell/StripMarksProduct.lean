/-
Le Chen. Marks in independent children at fixed parent exterior. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMarksTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMarks

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n r : ℕ} {A S : ℝ} {D : Fin n → ℤ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
lemma product_mass (hi : iIndepFun (fun i ω k => D i k ω) P)
    {m : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (x : Fin m → ℤ) (A S : ℝ) :
    P.real (⋂ i, stripMark D A S (f i) (x i)) =
      ∏ i, P.real (stripMark D A S (f i) (x i)) := by
  let T := fun i : Fin m => {z : ℤ → ℝ | A^(-(20:ℝ))*S < |z (x i)|}
  have hm (i : Fin m) : MeasurableSet (T i) :=
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_pi_apply (x i)))
  have he := iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hi.precomp hf.injective)
    Finset.univ (sets:=T) (fun i _ => hm i)
  have h : P (⋂ i, stripMark D A S (f i) (x i)) =
      ∏ i, P (stripMark D A S (f i) (x i)) := by
    simpa only [Finset.mem_univ,iInter_true] using! he
  rw [measureReal_def,h,ENNReal.toReal_prod]
  rfl

omit [IsProbabilityMeasure P] in
lemma fixed_list (hi : iIndepFun (fun i ω k => D i k ω) P)
    {p : ℝ} (hb : ∀ i k, P.real (stripMark D A S i k) ≤ p)
    {m : ℕ} {f : Fin m → Fin n} (hf : StrictMono f) (x : Fin m → ℤ) :
    P.real (⋂ i, stripMark D A S (f i) (x i)) ≤ p^m := by
  rw [product_mass hi hf x]
  exact (Finset.prod_le_prod₀ (fun _ _ => measureReal_nonneg)
    (fun i _ => hb (f i) (x i))).trans_eq (by simp)

end StripMarks

end TetrominoDeposition.Cell
