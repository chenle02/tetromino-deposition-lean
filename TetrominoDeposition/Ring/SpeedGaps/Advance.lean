/-
Le Chen. Move the cut forward by exactly one block. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.SpeedGaps.Cut
public import TetrominoDeposition.Ring.SpeedGaps.Price

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring.SpeedGaps

open Graphical Lift Returns
attribute [local instance] Lift.wordSpace Lift.wordSingleton

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {L : ℕ} [NeZero L]

/-- A deterministic score with the middle word written last in the arguments. -/
def score (a b w : List (Letter (2*L))) : ℝ :=
  peak (run (a ++ w ++ b) 0)

lemma score_prices (a b w : List (Letter (2*L))) (hb : Fits b) :
    score a b w = peak (fun x => price b x + run w (run a 0) x) := by
  rw [score, run_append, run_append, price_eq hb]

lemma move_cut (hm : MarkedClocks α P N M) (fit : ∀ w : List (Letter (2*L)), Fits w)
    {s t b : Time} (hst : s ≤ t) (htb : t ≤ b) {g : ℝ}
    (gain : ∀ a b' : List (Letter (2*L)), g ≤
      (∫ z, score a b' (sliceWord (2*L) (N z) (M z) s t) ∂P) -
        ∫ z, score a b' (doubled (sliceWord L (N z) (M z) s t)) ∂P) :
    g ≤ (∫ q, cut L N M t b q ∂P.prod P) - ∫ q, cut L N M s b q ∂P.prod P := by
  have md : Measurable (doubled (L := L)) := measurable_of_countable _
  have hi := (Passages.slice_indep L hm hst htb).symm.comp md md
  have hj := Passages.slice_indep (2*L) hm (bot_le : 0 ≤ s) hst
  refine advance (slice_meas (2*L) hm 0 s) (slice_meas (2*L) hm s t)
    (md.comp (slice_meas L hm s t)) (md.comp (slice_meas L hm t b)) hj hi score
    (cut_integrable hm fit s b) (cut_integrable hm fit t b) ?_ ?_ gain
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (regular_ae hm.1)] with p hp
    rw [cut, slice_append L hp (M p.2) hst htb, score, List.append_assoc]
    simp only [Function.comp_apply, doubled, List.flatMap_append]
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (regular_ae hm.1)] with p hp
    rw [cut, slice_append (s := 0) (2*L) hp (M p.1) (bot_le : 0 ≤ s) hst, score, Function.comp_apply]

/-- All cuts use the same endpoint b = k d. The block count stays
arbitrary while the duration d is fixed by the match. -/
lemma all_cuts (hm : MarkedClocks α P N M) (hL : 3 ≤ L)
    (fit : ∀ w : List (Letter (2*L)), Fits w) (d : Time) (g : ℝ)
    (gain : ∀ s t : Time, (t : ℝ) - s = (d : ℝ) →
      ∀ a b' : List (Letter (2*L)), g ≤
        (∫ z, score a b' (sliceWord (2*L) (N z) (M z) s t) ∂P) -
          ∫ z, score a b' (doubled (sliceWord L (N z) (M z) s t)) ∂P)
    (k : ℕ) : ∃ m : ℕ → ℝ,
      m 0 = flatMean L P N M (k * d) ∧ m k = flatMean (2*L) P N M (k * d) ∧
      ∀ j, j < k → g ≤ m (j+1) - m j := by
  let b := (k : Time) * d
  let t := fun j : ℕ => (j : Time) * d
  refine ⟨fun j => ∫ q, cut L N M (t j) b q ∂P.prod P, ?_, cut_end hm L b, ?_⟩
  · simpa only [t, Nat.cast_zero, zero_mul] using cut_start hm hL fit b
  intro j hj
  have mono : Monotone t := fun _ _ h => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr h) (bot_le : 0 ≤ d)
  have he : (t (j+1) : ℝ) - t j = (d : ℝ) := by
    simp only [t, Nat.cast_add, Nat.cast_one, add_mul, one_mul, NNReal.coe_add,
      add_sub_cancel_left]
  exact move_cut hm fit (mono (Nat.le_succ j)) (mono (Nat.succ_le_of_lt hj))
    (gain _ _ he)

end TetrominoDeposition.Ring.SpeedGaps
