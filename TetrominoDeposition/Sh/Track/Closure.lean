/-
Le Chen. P:sh-chord A2, Chapter 20, first tracking phase. Sum the conditional costs along the
geometric schedule. Adapted from Cell/TrackingRecursion, FirstTrackingRun and
FreshTrackingClosure.
-/
module

public import TetrominoDeposition.Sh.Track.Step

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link.Track

open Graphical Cell Cell.Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} {H : TailParameters}
  {n : Counts} {b : Marks} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r m : ℝ}

lemma at_end (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks)
    (hy : atBudget v a w e E s x t y) :
    P.real (unpaid N M m v a w e E s t t x y) ≤ 0 := by
  have h : unpaid N M m v a w e E s t t x y = ∅ := by
    apply eq_empty_of_forall_notMem
    exact fun ω hω => hω (deliver_instant (N ω) (M ω) t hy)
  rw [h,measureReal_empty]

lemma run [IsProbabilityMeasure μ] (hc : Inputs μ P N M) (hH : H.Valid)
    (hr : H.τ+H.ε ≤ 1)
    (hq : 8 ≤ q) (hk : H.K ∈ markUsable P N M m H a q)
    (hw : |w| < a) (he : 0 < e) (hE : 0 ≤ E)
    (j : ℕ) (hj : 1000 ≤ (trackTime s j:ℝ)) (x : ℤ) :
    let v := centred (velocity P N M) m
    let t := trackTime s j
    let D := pieceBound H v a w s e E
    ∀ y, atBudget v a w e E s x s y →
      P.real (unpaid N M m v a w e E s t s x y) ≤
        ∑ i ∈ Finset.range j, testBill D (piecePower H) q i := by
  intro v t D
  have hs : 0 < (s:ℝ) := lt_of_lt_of_le (by linarith : 0 < (trackTime s j:ℝ)) (track_le s j)
  have hd : 0 ≤ D := by
    have ht := envelope_nonneg hH hw hs v e
    unfold D pieceBound
    positivity
  let F := fun i z => P.real (unpaid N M m v a w e E s t (trackTime s i) x z)
  let A := fun i => atBudget v a w e E s x (trackTime s i)
  have hn : ∀ y, A 0 y → F 0 y ≤ ∑ i ∈ Finset.range j, testBill D (piecePower H) q i := by
    refine pay_backwards _ (bill_nonneg hd _ _) (fun _ h => at_end P N M h) ?_
    intro i hi R hR h
    simp only [F,A,track_succ] at h
    have ht : t ≤ remainingPart (trackTime s i) := by
      rw [← track_succ]
      exact track_order s hi
    have hb := step_le hc hH hr hq hk hw he hE (track_large s hi.le hj)
      (track_le s i) ht hR x h
    have eq : (trackTime s i:ℝ)/s = (1-share)^i := by
      rw [track_real,mul_div_cancel_right₀ _ hs.ne']
    rw [eq] at hb
    exact hb
  simpa only [A,F,track_initial] using hn

end TetrominoDeposition.Sh.Link.Track

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord Track

/-- P:sh-chord step 2. Track from a fixed output down to the specified cut,
using the envelope at the supplied constant throughout. -/
theorem markTracking.{w} : MarkTracking.{w} := by
  intro μ _ _ Ω _ P _ N M hc m v H hH hr hp a q hq hk s w e E x y hw he hE hl j hj t A V F
  have hs : 0 < (s:ℝ) :=
    lt_of_lt_of_le (by linarith : 0 < (trackTime s j:ℝ)) (track_le s j)
  have hf : F = unpaid N M m v a w e E s t s x y := by
    ext ω
    exact not_congr (price_iff (N ω) (M ω) m t s y (A t) (V t) (V s y))
  rw [hf]
  have hd : 0 ≤ pieceBound H v a w s e E := by
    have hu := envelope_nonneg hH hw hs v e
    unfold pieceBound
    positivity
  have h := Track.run hc hH hr hq hk hw he hE j hj x y (begin_budget hs hl e)
  exact ⟨meas hc (track_le s j) _ _ _ _,h.trans (piece_series hd hp hq j)⟩

end TetrominoDeposition.Sh.Link
