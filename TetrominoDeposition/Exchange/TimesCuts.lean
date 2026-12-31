/-
Le Chen. The measure of the cuts over a set of unit cells and over a bounded range of
sites. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.TimesTarget
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Exchange

instance (α N : ℝ) : SigmaFinite (cuts α N) := by
  haveI : IsFiniteMeasure (ENNReal.ofReal α • volume.restrict (Ioo 0 N)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  unfold cuts
  infer_instance

/-- The unit cell of a cut. -/
def cell (o : Cut) : ℤ × ℤ := (⌊o.1⌋, o.2)

lemma cell_measurable : Measurable cell :=
  (Int.measurable_floor.comp measurable_fst).prodMk measurable_snd

lemma cuts_cell (α N : ℝ) (q : ℤ × ℤ) :
    cuts α N (cell ⁻¹' {q}) ≤ ENNReal.ofReal α := by
  have h : cell ⁻¹' {q} = Ico (q.1 : ℝ) (q.1+1) ×ˢ {q.2} := by
    ext o
    simp only [cell, mem_preimage, mem_singleton_iff, Prod.ext_iff, mem_prod, mem_Ico,
      Int.floor_eq_iff]
  rw [h, cuts, Measure.prod_prod, Measure.count_singleton, mul_one, smul_apply,
    smul_eq_mul]
  calc _ ≤ ENNReal.ofReal α * volume (Ico (q.1 : ℝ) (q.1+1)) := by
        gcongr; exact Measure.restrict_le_self
    _ = ENNReal.ofReal α := by simp

/-- Each counted cell has ν-measure at most α. -/
lemma cuts_cells (α N : ℝ) (S : Set (ℤ × ℤ)) :
    cuts α N (cell ⁻¹' S) ≤ ENNReal.ofReal α * Measure.count S := by
  have h : cell ⁻¹' S = ⋃ q : S, cell ⁻¹' {q.1} := by ext o; simp
  rw [h, Measure.count_apply S.to_countable.measurableSet]
  calc _ ≤ ∑' q : S, cuts α N (cell ⁻¹' {q.1}) := measure_iUnion_le _
    _ ≤ ∑' _ : S, ENNReal.ofReal α := tsum_le_tsum fun q => cuts_cell α N q.1
    _ = _ := by
      rw [ENNReal.tsum_const, mul_comm]
      rfl

/-- A weight at most c whose cuts lie in counted cells. -/
lemma cuts_counted {α N : ℝ} {f : Cut → ENNReal} {S : Set (ℤ × ℤ)} {c : ENNReal}
    (h : ∀ᵐ o ∂cuts α N, f o ≠ 0 → f o ≤ c ∧ cell o ∈ S) :
    ∫⁻ o, f o ∂cuts α N ≤ c * (ENNReal.ofReal α * Measure.count S) := by
  have hS : MeasurableSet (cell ⁻¹' S) := cell_measurable S.to_countable.measurableSet
  calc _ ≤ ∫⁻ o, (cell ⁻¹' S).indicator (fun _ => c) o ∂cuts α N := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with o ho
        by_cases h0 : f o = 0
        · simp [h0]
        · rw [indicator_of_mem (show o ∈ cell ⁻¹' S from (ho h0).2)]
          exact (ho h0).1
    _ = c * cuts α N (cell ⁻¹' S) := lintegral_indicator_const hS c
    _ ≤ _ := by gcongr; exact cuts_cells α N S

lemma count_sites {r : ℝ} (hr : 0 ≤ r) :
    Measure.count {z : ℤ | |(z : ℝ)| ≤ r} ≤ ENNReal.ofReal (2*r+1) := by
  have h : {z : ℤ | |(z : ℝ)| ≤ r} = (Finset.Icc (-⌊r⌋) ⌊r⌋ : Finset ℤ) := by
    ext z
    simp only [mem_ofPred_eq, abs_le, Finset.coe_Icc, mem_Icc, Int.le_floor]
    rw [neg_le, neg_le (a := ⌊r⌋), Int.le_floor]
    push_cast
    rfl
  have h0 : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr hr
  rw [h, Measure.count_apply_finset, Int.card_Icc, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ((⌊r⌋ + 1 - -⌊r⌋).toNat : ℝ) = 2*(⌊r⌋ : ℝ)+1 := by
    have : ((⌊r⌋ + 1 - -⌊r⌋).toNat : ℤ) = 2*⌊r⌋+1 := by omega
    exact_mod_cast this
  rw [h1]
  linarith [Int.floor_le r]

/-- Total measure of the cuts at sites at most r in absolute value. -/
lemma cuts_sites {α N r : ℝ} (hr : 0 ≤ r) :
    cuts α N {o | |(o.2 : ℝ)| ≤ r} ≤
      ENNReal.ofReal α * ENNReal.ofReal N * ENNReal.ofReal (2*r+1) := by
  have h : {o : Cut | |(o.2 : ℝ)| ≤ r} = univ ×ˢ {z : ℤ | |(z : ℝ)| ≤ r} := by ext o; simp
  rw [h, cuts, Measure.prod_prod]
  gcongr
  · simp
  · exact count_sites hr

/-- A weight at most c at sites at most r. -/
lemma cuts_bounded {α N r : ℝ} (hr : 0 ≤ r) {f : Cut → ENNReal} {c : ENNReal}
    (h : ∀ᵐ o ∂cuts α N, f o ≠ 0 → f o ≤ c ∧ |(o.2 : ℝ)| ≤ r) :
    ∫⁻ o, f o ∂cuts α N ≤
      c * (ENNReal.ofReal α * ENNReal.ofReal N * ENNReal.ofReal (2*r+1)) := by
  have hS : MeasurableSet {o : Cut | |(o.2 : ℝ)| ≤ r} :=
    measurable_snd (show MeasurableSet {z : ℤ | |(z : ℝ)| ≤ r} from
      (Set.to_countable _).measurableSet)
  calc _ ≤ ∫⁻ o, {o : Cut | |(o.2 : ℝ)| ≤ r}.indicator (fun _ => c) o ∂cuts α N := by
        refine lintegral_mono_ae ?_
        filter_upwards [h] with o ho
        by_cases h0 : f o = 0
        · simp [h0]
        · rw [indicator_of_mem (show o ∈ {o : Cut | |(o.2 : ℝ)| ≤ r} from (ho h0).2)]
          exact (ho h0).1
    _ = c * cuts α N {o | |(o.2 : ℝ)| ≤ r} := lintegral_indicator_const hS c
    _ ≤ _ := by gcongr; exact cuts_sites hr

end TetrominoDeposition.Exchange
