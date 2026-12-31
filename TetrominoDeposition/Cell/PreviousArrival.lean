/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.StairLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma separate_arrival (hn : regular n) (h : n z s + k < n z t) :
    ∃ q : TrialCut s t, n z s + k ≤ n z (trialTime q) ∧ n z (trialTime q) < n z t := by
  let j := n z s + k
  let u := arrival n z t j
  have hu : u ≤ t := arrival_horizon _ _ _ _
  have hs : s < u := before_arrival hn h (by omega)
  have he : ∃ v, s ≤ v ∧ v < u ∧ j ≤ n z v := by
    by_cases hk : k = 0
    · exact ⟨s,le_rfl,hs,by simp [j,hk]⟩
    have hj : j-1 < j := by unfold j; omega
    have ha : n z s ≤ j-1 := by unfold j; omega
    have hb := hj.trans h
    obtain ⟨hr,he⟩ := arrival_spec hn hb
    refine ⟨arrival n z t (j-1),(before_arrival hn hb ha).le,arrival_order hn hj h,?_⟩
    rw [((hn z).2.2.2.2 _ hr).1,he]
    omega
  obtain ⟨v,hv,hvu,hj⟩ := he
  obtain ⟨q,hq,hq'⟩ := trialTime_between hvu
  refine ⟨⟨q,hv.trans_lt hq,hq'.trans_le hu⟩,hj.trans ((hn z).2.1 hq.le),?_⟩
  have hl : n z (trialTime q) ≤ j := le_of_not_gt fun hg =>
    hq'.not_ge (arrival_le (hn z).2.1 hg)
  exact hl.trans_lt h

lemma stair_constant {X : ClockField} (hn : regular (fun i => X (i,true)))
    (s t : Time) (z : ℤ) (k : ℕ) :
    stair X s k (fun _ => z) t ↔ k ≤ X (z,true) t - X (z,true) s := by
  induction k generalizing t with
  | zero => simp [stair]
  | succ k ih =>
    rw [stair]
    constructor
    · rintro ⟨q,hc,hg⟩
      have hl := (hn z).2.1 q.property.1.le
      have hh := (ih _).mp hc
      change X (z,true) s ≤ X (z,true) (trialTime q) at hl
      omega
    · intro h
      obtain ⟨q,he,hl⟩ := separate_arrival hn (s:=s) (t:=t) (z:=z) (k:=k)
        (show X (z,true) s + k < X (z,true) t by omega)
      exact ⟨q,(ih _).mpr (Nat.le_sub_of_add_le' he),hl⟩

end TetrominoDeposition.Cell
