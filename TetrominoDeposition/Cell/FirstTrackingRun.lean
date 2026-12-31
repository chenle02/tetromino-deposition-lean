/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.TrackingRecursion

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

lemma track_large (s : Time) {i j : ℕ} (hi : i ≤ j) (hj : 1000 ≤ (trackTime s j:ℝ)) :
    1000 ≤ (trackTime s i:ℝ) := hj.trans ((track_order s) hi)

lemma begin_budget (hs : 0 < (s:ℝ)) (h : tiltLoss v a s ((x:ℝ)-y) w ≤ E) (e : ℝ) :
    atBudget v a w e E s x s y := by
  unfold atBudget pieceTolerance
  rw [div_self hs.ne',Real.one_rpow,mul_one]
  exact add_le_add_left h _

lemma tracking_run (hc : MarkedClocks α P N M) (hH : H.Valid)
    (hr : H.τ+H.ε ≤ 1) (hp : 1/8 ≤ piecePower H)
    (hq : 8 ≤ q) (hk : H.K ∈ usable P N M H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (j : ℕ) (hj : 1000 ≤ (trackTime s j:ℝ)) (x : ℤ) :
    let v := velocity P N (marks ∘ M)
    let t := trackTime s j
    let D := pieceBound H v a w s e E
    ∀ y, atBudget v a w e E s x s y →
      P.real (carryFailure N M v a w e E s t s x y) ≤
        ∑ i ∈ Finset.range j, testBill D (piecePower H) q i := by
  intro v t D
  have hs : 0 < (s:ℝ) := lt_of_lt_of_le (by linarith : 0 < (trackTime s j:ℝ)) (track_le s j)
  have hd : 0 ≤ D := by
    have ht := envelope_nonneg hH hw hs v e
    unfold D pieceBound
    positivity
  let F := fun i z => P.real (carryFailure N M v a w e E s t (trackTime s i) x z)
  let A := fun i => atBudget v a w e E s x (trackTime s i)
  have hn : ∀ y, A 0 y → F 0 y ≤ ∑ i ∈ Finset.range j, testBill D (piecePower H) q i := by
    refine pay_backwards _ (bill_nonneg hd _ _) (fun _ h => carry_end P N M h) ?_
    intro i hi R hR h
    simp only [F,A,track_succ] at h
    have ht : t ≤ remainingPart (trackTime s i) := by
      rw [← track_succ]
      exact track_order s hi
    have hb := piece_extension hc hH hr hp hq hk hw he hE (track_large s hi.le hj)
      (track_le s i) ht hR x h
    have eq : (trackTime s i:ℝ)/s = (1-share)^i := by
      rw [track_real,mul_div_cancel_right₀ _ hs.ne']
    rw [eq] at hb
    exact hb
  simpa only [A,F,track_initial] using hn

end Chord

end TetrominoDeposition.Cell
