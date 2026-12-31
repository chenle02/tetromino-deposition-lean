/-
Le Chen. Reading candidate marks in each stream's own launch order. For the fixed-fraction
meeting argument, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.MarkSlot

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {K : Bits} {i : ℤ} {t : Time} {e : Bool} {k j : ℕ}

lemma slot_ne_test (i : ℤ) (e : Bool) (k j : ℕ) (hj : j ≠ 0) :
    MeasurableSet {K : Bits | originalSlot K e i k = j} := by
  simp only [slot_iff_of_ne hj,ofPred_and]
  have h : Measurable fun K : Bits => tally e (fun l => K (i,l)) j :=
    (tally_measurable e).comp (measurable_const.prodMk
      (Measurable.of_eval fun l => measurable_pi_apply (i,l)))
  exact (measurableSet_eq_fun (measurable_pi_apply (i,j)) measurable_const).inter
    (measurableSet_eq_fun h measurable_const)

lemma slot_meas (i : ℤ) (e : Bool) (k : ℕ) :
    Measurable fun K : Bits => originalSlot K e i k := by
  apply measurable_to_countable'
  intro j
  by_cases hj : j = 0
  · subst j
    have he : {K : Bits | originalSlot K e i k = 0} =
        (⋃ n : ℕ, {K : Bits | originalSlot K e i k = n+1})ᶜ := by
      ext K
      simp only [mem_ofPred_eq,mem_compl_iff,mem_iUnion]
      cases originalSlot K e i k <;> simp
    change MeasurableSet {K : Bits | originalSlot K e i k = 0}
    rw [he]
    exact (MeasurableSet.iUnion fun n => slot_ne_test i e k _ (Nat.succ_ne_zero n)).compl
  · exact slot_ne_test i e k j hj

lemma compress_meas (e : Bool) :
    Measurable fun p : Bits × Bits => compress p.1 e p.2 := by
  refine Measurable.of_eval fun ⟨i,k⟩ => ?_
  have he : Measurable fun p : ℕ × Bits => p.2 (i,p.1) :=
    measurable_from_prod_countable_right fun l => measurable_pi_apply (i,l)
  exact he.comp (((slot_meas i e k).comp measurable_fst).prodMk measurable_snd)

lemma compress_fixed (K : Bits) (e : Bool) :
    Measurable (compress K e) := (compress_meas e).comp (measurable_const.prodMk measurable_id)

end TetrominoDeposition.Cell
