/-
Le Chen. Independent input and shifted launch word.
-/
module

public import TetrominoDeposition.Ring.FinalCount.Fresh
public import TetrominoDeposition.Ring.Strip
public import TetrominoDeposition.Ring.Relative

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.Ring.FinalCount

open Graphical

attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {S : Type u} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
  {L : ℕ} [NeZero L] {α : unitInterval} {Z : S → Stream L}

def suffix (j : ℕ) (z : Stream L) (m : ℕ) :=
  (List.range m).map (later j z)

omit [NeZero L] in
lemma run_suffix (j : ℕ) (z : Stream L) (m : ℕ) :
    run (suffix j z m) (height z j) = height z (j+m) := by
  unfold height
  rw [prefix_cut z (Nat.le_add_right j m), Nat.add_sub_cancel_left, run_append]
  rfl

lemma word_meas (L : ℕ) [NeZero L] :
    Measurable (fun x : Stream L × ℕ => (List.range x.2).map x.1) := by
  refine measurable_from_prod_countable_left fun m => ?_
  simp only [prefix_list]
  exact (measurable_of_countable (fun w : Fin m → Letter L => List.ofFn w)).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.val)

lemma independent {J : S → ℕ} (hz : IID Q (letterLaw L (Cell.cellLaw α)) Z)
    (hm : Measurable J) (hi : IndepFun J Z Q) (j : ℕ) :
    Measurable (fun ξ => height (Z ξ) j) ∧
    IndepFun (fun ξ => height (Z ξ) j) (fun ξ => suffix j (Z ξ) (J ξ)) Q := by
  let f := fun z : Stream L => fun i : Fin j => z i.val
  let g := fun w : Fin j → Letter L => run (List.ofFn w) 0
  have mf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply i.val
  have mg : Measurable g := measurable_of_countable _
  have ml : Measurable (later (E := Letter L) j) :=
    Measurable.of_eval fun i => measurable_pi_apply (j+i)
  have h := regroup (mf.comp hz.1) (ml.comp hz.1) hm (hz.strip j)
    (hi.comp measurable_id (mf.prodMk ml))
  have he : (fun ξ => height (Z ξ) j) = g ∘ (f ∘ Z) := by
    funext ξ
    rw [height, prefix_list]
    rfl
  rw [he]
  exact ⟨mg.comp (mf.comp hz.1), h.comp mg (word_meas L)⟩

lemma shifted {J : S → ℕ} (hz : IID Q (letterLaw L (Cell.cellLaw α)) Z)
    (hm : Measurable J) (hi : IndepFun J Z Q) (j m : ℕ)
    (hl : HasLaw J (poissonMeasure m) Q) (r : Time) (hr : (r:ℝ) = (m:ℝ)/L)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {w : Ω → List (Letter L)}
    (hw : PoissonEstimates.prefixLaw α P w r) :
    IdentDistrib (fun ξ => suffix j (Z ξ) (J ξ)) w Q P := by
  refine hw S Q _ (hz.later j) J hm
    (hi.comp measurable_id (Measurable.of_eval fun i => measurable_pi_apply (j+i))) ?_
  have e : (L:Time) * r = m := by
    apply NNReal.eq
    simp only [NNReal.coe_mul, NNReal.coe_natCast, hr, mul_div_cancel₀ _
      (Nat.cast_ne_zero.mpr (NeZero.ne L) : (L:ℝ) ≠ 0)]
  rwa [e]

end TetrominoDeposition.Ring.FinalCount
