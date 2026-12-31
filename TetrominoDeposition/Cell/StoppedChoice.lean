/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.CountableChoiceBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r : ℝ}

lemma stop_choice (hc : MarkedClocks α P N M) (ht : t ≤ l)
    {G : ℤ → Prop} {A : ℤ → Prop} {V U : ℤ → ℝ} {J : Ω → ℤ}
    (hi : IndepFun J (atCut l ∘ recordOf N (marks ∘ M)) P) (hm : Measurable J)
    (hd : 0 ≤ D)
    (hu : ∀ z, G z → P.real (failedAt N M t l A V z (U z)) ≤ D) :
    P.real {ω | G (J ω) ∧ ω ∈ failedAt N M t l A V (J ω) (U (J ω))} ≤ D := by
  classical
  let B := fun z => if G z then rejected ⟨(t,l),ht⟩ A V z (U z) else ∅
  have hb (z : ℤ) : MeasurableSet (B z) := by
    unfold B
    split
    · exact rejected_meas _ _ _ _ _
    · exact MeasurableSet.empty
  have hu' (z : ℤ) :
      P.real ((atCut l ∘ recordOf N (marks ∘ M)) ⁻¹' B z) ≤ D := by
    unfold B
    split
    · next hg =>
      rw [measureReal_congr (rejected_past hc ht A V z (U z))]
      exact hu z hg
    · simpa using hd
  refine le_trans (le_of_eq (measureReal_congr ?_)) (countable_choice_bound hi hm B hb hd hu')
  filter_upwards [search_event hc.1] with ω hn
  by_cases h : G (J ω)
  · simp only [mem_ofPred_eq,h,true_and,B,ite_eq_left h,comp_apply,recordOf,failedAt]
    exact (rejected_iff hn.1 _ ht A V _ _).symm
  simp [h,B]

end Chord

end TetrominoDeposition.Cell
