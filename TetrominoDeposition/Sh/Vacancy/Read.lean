/- Le Chen. X1a. The shifted maximum as an offer test. Measurability in price. -/
module

public import TetrominoDeposition.Sh.Vacancy.Sum

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

variable {D : Rows} {b : ℝ} {i j z : ℤ} {F H : Scores}

lemma value_le (h : BoundedRows D) (b : ℝ) (v : WithBot ℝ) :
    value (hat D b) D.H ≤ v ↔ ∀ i, combined D b i + D.H (dest D b i) ≤ v := by
  constructor
  · intro e i
    exact (add_le_add_left (dest_le _ _ _) _).trans
      ((le_csSup (Exchange.PriceIdentity.gSup_range_finite _ (h.shift b)).bddAbove
        ⟨dest D b i,rfl⟩).trans e)
  intro e
  apply csSup_le (range_nonempty _)
  rintro _ ⟨i,rfl⟩
  change hat D b i + D.H i ≤ v
  rw [hat,Exchange.PriceSample.shiftArr,← max_add_add_right]
  apply max_le
  · split
    · rw [WithBot.bot_add]; exact bot_le
    next hi => simpa only [dest,ite_eq_right hi] using e i
  · split
    next hi => simpa only [dest,ite_eq_left hi,add_sub_cancel_right] using e (i+1)
    · rw [WithBot.bot_add]; exact bot_le

lemma lt_base (h : BoundedRows D) (b r : ℝ) :
    r < base D b ↔ ∃ i, (↑r : WithBot ℝ) < combined D b i + D.H (dest D b i) := by
  rw [← WithBot.coe_lt_coe,← h.base_eq,← not_le,value_le h]
  simp

lemma meas_false (D : Rows) (i : ℤ) :
    MeasurableSet {b : ℝ | D.A i < D.B i + ↑b} := by
  cases D.A i <;> cases D.B i <;> simp [← WithBot.coe_add,-measurableSet_setOfPred]
  apply measurableSet_lt <;> fun_prop

lemma meas_strict (D : Rows) (i : ℤ) :
    MeasurableSet {b : ℝ | D.B i + ↑b < D.A i} := by
  cases D.A i <;> cases D.B i <;> simp [← WithBot.coe_add,-measurableSet_setOfPred]
  apply measurableSet_lt <;> fun_prop

lemma meas_true (D : Rows) (i : ℤ) : MeasurableSet {b : ℝ | label D b i = some true} := by
  simp only [true_iff,← not_lt]
  by_cases e : D.A i = ⊥
  · simp [e]
  simp only [e, ne_eq, not_false_eq_true, and_true]
  exact (meas_false D i).compl

lemma meas_base (h : BoundedRows D) : Measurable (base D) := by
  apply measurable_of_Ioi
  intro r
  have e : base D ⁻¹' Ioi r =
      ⋃ i, {b : ℝ | (↑r : WithBot ℝ) < combined D b i + D.H (dest D b i)} := by
    ext b
    simp [lt_base h]
  rw [e]
  apply MeasurableSet.iUnion
  intro i
  have mh : Measurable (fun b => (D.H (dest D b i)).unbotD 0) := by
    simp only [dest,apply_ite]
    exact Measurable.ite (meas_true D i) measurable_const measurable_const
  have hh (b : ℝ) : D.H (dest D b i) = ↑((D.H (dest D b i)).unbotD 0) := by
    obtain ⟨v,hv⟩ := WithBot.ne_bot_iff_exists.mp (h.cont (dest D b i))
    rw [← hv]; rfl
  simp only [combined,← max_add_add_right,lt_max_iff]
  conv => arg 1; arg 1; ext b; rw [hh b]
  rw [Set.ofPred_or]
  apply MeasurableSet.union
  · cases D.A i <;> simp [← WithBot.coe_add,-measurableSet_setOfPred]
    apply measurableSet_lt <;> fun_prop
  · cases D.B i <;> simp [← WithBot.coe_add,-measurableSet_setOfPred]
    apply measurableSet_lt <;> fun_prop

lemma meas_gain (h : BoundedRows D) (z : ℤ) : Measurable (gain D z) := by
  have mf (j : ℤ) : Measurable (fun b => first D b j) := meas_base (h.up j)
  have me (j : ℤ) (m : ℝ → Missing) (hs : Measurable fun b => (m b).score)
      (hh : Measurable fun b => (D.H (m b).site).unbotD 0) :
      Measurable fun b => excess D b j (m b) :=
    ((hs.add hh).sub (mf j)).max measurable_const
  refine Measurable.ite ((meas_strict D z).inter (meas_false D (z+1))) ?_ measurable_const
  apply Measurable.add
  · apply me z (fun b => missingLeft z (D.A z |>.unbotD 0) ((D.B (z+1)).unbotD 0 + b))
    · exact measurable_const.min (measurable_const.add measurable_id)
    · simp only [missingLeft,apply_ite]
      apply Measurable.ite _ measurable_const measurable_const
      apply measurableSet_lt <;> fun_prop
  · apply me (z+1) (fun b => missingRight z (D.A z |>.unbotD 0) ((D.B (z+1)).unbotD 0 + b))
    · exact measurable_const.min ((measurable_const.add measurable_id).add measurable_const)
    · simp only [missingRight,apply_ite]
      apply Measurable.ite _ measurable_const measurable_const
      apply measurableSet_lt <;> fun_prop

end TetrominoDeposition.Sh.Vacancy
