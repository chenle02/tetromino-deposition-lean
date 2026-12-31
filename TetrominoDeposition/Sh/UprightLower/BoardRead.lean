/- Le Chen. I6. Book, Chapter 20. Q0 records -1 for a missing arrival, so require a
nonnegative pair value. -/
module

public import TetrominoDeposition.Sh.UprightLower.BoardMeet
public import TetrominoDeposition.Sh.UprightLower.IdentityDiff

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma Meet_null (hN : Clocks P N) (t : Time) (m : ℕ) :
    NullMeasurableSet {ω | Meet N t m ω} P := by
  let w : Cell.Window := ⟨(t/2,t),half_le_time t⟩
  let S := fun (z j : ℤ) => {ω | best (3/4) (N ω) full (t/2) t z j +
    (continuation (N ω) (t/2) z : WithBot ℝ) = ↑(field N t 0 j ω)}
  have hm (z j : ℤ) : NullMeasurableSet (S z j) P := by
    let V := fun ω => pairValue (3/4) (N ω) w z j
    have hv : AEMeasurable V P := Anchor.pair_ae Growth.move_mem hN w z j
    have hF := (score_memLp hN (t/2) z).aemeasurable
    have hG := (score_memLp hN t j).aemeasurable
    have h : S z j = {ω | 0 ≤ V ω} ∩
        {ω | V ω + field N (t/2) 0 z ω = field N t 0 j ω} := by
      ext ω
      simp only [S,mem_ofPred_eq,mem_inter_iff,V,pairValue,w]
      by_cases he : best (3/4) (N ω) full (t/2) t z j = ⊥
      · simp [he]
      obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp he
      simp only [← hq, WithBot.unbotD_coe, Anchor.best_nonneg Growth.move_mem hq.symm,
        true_and, ← WithBot.coe_add, WithBot.coe_eq_coe]
      rfl
    rw [h]
    exact (nullMeasurableSet_le aemeasurable_const hv).inter
      (nullMeasurableSet_eq_fun (hv.add hF) hG)
  refine (NullMeasurableSet.iUnion fun z => (hm z 0).inter (hm z m)).congr ?_
  filter_upwards [(depth_and_good hN).2] with ω hn
  rw [mem_iUnion]
  exact (Meet_iff (N:=N) (ω:=ω) hn t m).symm

end TetrominoDeposition.Sh.Upright.Ties
