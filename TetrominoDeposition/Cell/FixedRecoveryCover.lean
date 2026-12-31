/-
Le Chen. Summing null-measurable recovery events. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedRecoveryWindows

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℕ}

private lemma charge_meas (hz : AEMeasurable Z μ) {E : Set Ω} (he : NullMeasurableSet E μ)
    (j : ℕ) : AEMeasurable (E.indicator (fun w => ((Z w : ℝ≥0∞) + (0:ℕ))^j)) μ := by
  have h : AEMeasurable (fun w => (Z w:ℝ≥0∞)) μ :=
    (MeasurableEmbedding.natCast (α := ℝ≥0∞)).measurable.comp_aemeasurable hz
  simpa only [Nat.cast_zero, add_zero] using (h.pow_const j).indicator₀ he

private lemma charge_union {ι : Type} [Countable ι] (hz : AEMeasurable Z μ)
    {E : ι → Set Ω} (he : ∀ i, NullMeasurableSet (E i) μ) (j : ℕ) :
    charge μ (⋃ i, E i) Z 0 j ≤ ∑' i, charge μ (E i) Z 0 j := by
  unfold charge
  rw [← lintegral_tsum (fun i => charge_meas hz (he i) j)]
  refine lintegral_mono fun w => ?_
  by_cases hw : w ∈ ⋃ i, E i
  · rw [indicator_of_mem hw]
    obtain ⟨i, hi⟩ := mem_iUnion.mp hw
    refine le_trans ?_ (le_tsum _ i)
    rw [indicator_of_mem hi]
  · rw [indicator_of_notMem hw]
    exact bot_le

private lemma choice_sum {d : ℕ} {S : Fin d → Set Ω} (hz : AEMeasurable Z μ)
    (hs : ∀ q, NullMeasurableSet (S q) μ) {j : ℕ} {v : ℝ≥0∞}
    (hb : ∀ q, charge μ (S q) Z 0 j ≤ v) :
    charge μ (⋃ q, S q) Z 0 j ≤ d * v := by
  refine (charge_union hz hs j).trans ((tsum_le_tsum hb).trans ?_)
  simp [tsum_fintype]

/-- The cover need not be disjoint. Only retained failures enter either sum. -/
lemma cover_sum {E : Set Ω} {d j : ℕ} {m : ℕ → ℕ} {p : ℕ → Prop} [DecidablePred p]
    {S : Fin d → Set Ω} {F : (l : ℕ) → Fin (m l) → Set Ω}
    {v : ℝ≥0∞} {V : ℕ → ℝ≥0∞} (hz : AEMeasurable Z μ)
    (hs : ∀ q, NullMeasurableSet (S q) μ) (hf : ∀ l q, NullMeasurableSet (F l q) μ)
    (hc : ∀ᵐ w ∂μ, w ∈ E ↔ (∃ q, w ∈ S q) ∨ ∃ l, p l ∧ ∃ q, w ∈ F l q)
    (h₁ : ∀ q, charge μ (S q) Z 0 j ≤ v)
    (h₂ : ∀ l, p l → ∀ q, charge μ (F l q) Z 0 j ≤ V l) :
    NullMeasurableSet E μ ∧ charge μ E Z 0 j ≤
      d * v + ∑' l, (if p l then m l * V l else 0) := by
  let R := fun l => if p l then ⋃ q, F l q else ∅
  have hr : ∀ l, NullMeasurableSet (R l) μ := by
    intro l
    unfold R
    split
    · exact NullMeasurableSet.iUnion (hf l)
    · exact MeasurableSet.empty.nullMeasurableSet
  have ht := NullMeasurableSet.iUnion hs
  have he : E =ᵐ[μ] (⋃ q, S q) ∪ (⋃ l, R l) := by
    filter_upwards [hc] with w hw
    simp only [mem_union, hw, mem_iUnion]
    apply or_congr_right
    refine exists_congr fun l => ?_
    by_cases h : p l <;> simp [R, h]
  refine ⟨(ht.union (NullMeasurableSet.iUnion hr)).congr he.symm, ?_⟩
  refine le_trans (b := charge μ (⋃ q, S q) Z 0 j + charge μ (⋃ l, R l) Z 0 j) ?_ ?_
  · unfold charge
    rw [← lintegral_add_left' (charge_meas hz ht j)]
    refine lintegral_mono_ae ?_
    filter_upwards [he] with w hw
    by_cases h : w ∈ E
    · rw [indicator_of_mem h]
      rcases hw.mp h with h' | h'
      · rw [indicator_of_mem h']
        exact le_self_add
      · rw [indicator_of_mem h']
        exact le_add_self
    · rw [indicator_of_notMem h]
      exact bot_le
  · refine add_le_add (choice_sum hz hs h₁) ((charge_union hz hr j).trans ?_)
    refine tsum_le_tsum fun l => ?_
    by_cases h : p l
    · simpa only [R, h, ite_true] using choice_sum hz (hf l) (h₂ l h)
    · simp [R, h, charge]

lemma moment_sum (U : Ω → Set ℤ) (j : ℕ) (hz : AEMeasurable Z μ)
    (he : ∀ i, NullMeasurableSet {w | i ∈ U w} μ)
    (hu : ∀ᵐ w ∂μ, (U w).Finite) (hn : ∀ w, (U w).ncard = Z w) :
    (∫⁻ w, (Z w:ℝ≥0∞)^(j+1) ∂μ) = ∑' i, charge μ {w | i ∈ U w} Z 0 j := by
  classical
  unfold charge
  rw [← lintegral_tsum (fun i => charge_meas hz (he i) j)]
  refine lintegral_congr_ae ?_
  filter_upwards [hu] with w hw
  simp only [indicator_apply, mem_ofPred_eq, Nat.cast_zero, add_zero]
  rw [tsum_eq_sum (s := hw.toFinset) (fun i hi => ite_eq_right (by simpa using hi)),
    Finset.sum_congr rfl (g := fun _ => (Z w:ℝ≥0∞)^j)
      (fun i hi => ite_eq_left (by simpa using hi)), Finset.sum_const, nsmul_eq_mul,
    ← ncard_eq_toFinset_card _ hw, hn, pow_succ, mul_comm]

end FixedCount

end TetrominoDeposition.Cell
