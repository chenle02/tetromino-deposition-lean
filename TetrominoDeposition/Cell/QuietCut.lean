module

public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Graphical.Regular

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

/-- A positive probability at a fixed time would bound the expected
count in every sufficiently short interval ending there away from zero. -/
lemma quiet_at (hn : RateOne P N) (i : ℤ) (t : Time) :
    ∀ᵐ ω ∂P, ¬ ring (N ω) i t := by
  let A := {ω | regular (N ω) ∧ ring (N ω) i t}
  suffices h : P A = 0 by
    have ha : ∀ᵐ ω ∂P, ω ∉ A := by simpa only [ae_iff,not_not,ofPred_mem_eq] using h
    filter_upwards [ha, regular_ae hn] with ω hω hr
    exact fun hring => hω ⟨hr,hring⟩
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  by_cases ht : 0 < t
  · by_contra! hp
    let ε : Time := ⟨_,hp.le⟩
    obtain ⟨s,hs,hst⟩ := exists_between (tsub_lt_self ht (show 0 < ε from hp))
    have hsub : A ⊆ {ω | N ω i t - N ω i s ≠ 0} := by
      rintro ω ⟨hω,hj⟩
      exact (Nat.sub_pos_of_lt (((hω i).2.1.le_leftLim hst).trans_lt hj.2)).ne'
    have h := measureReal_mono (μ := P) hsub
    rw [(hn.2.2.2.2 i s t hst.le).measureReal_eq (p := fun m => m ≠ 0)
      (to_countable _).measurableSet] at h
    have small : t - s < ε := (tsub_lt_iff_left hst.le).mpr
      ((le_tsub_add : t ≤ t - ε + ε).trans_lt (add_lt_add_left hs ε))
    exact (h.trans (CountingPath.nonzero_bound _)).not_gt (NNReal.coe_lt_coe.mpr small)
  · have e : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h => ht h.2.1
    simp [e]

end TetrominoDeposition.Cell
