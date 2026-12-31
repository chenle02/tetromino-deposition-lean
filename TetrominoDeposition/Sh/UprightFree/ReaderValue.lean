/-
Le Chen. I11b. The same reader for all thresholds in the closed slab. Book, Chapters 16
and 20.
-/
module

public import TetrominoDeposition.Sh.UprightFree.Reader

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.A2

open Graphical Shells Shells.Variables

lemma someHit_reader (S : Scales) (v : ℝ) (e : Time) (s : ℝ) (z i j : ℤ) (b : ℝ) :
    ∃ E : Set Counts, MeasurableSet E ∧ ∀ n, regular n →
      (n ∈ E ↔ SomeHit S v e s z i j b n) := by
  choose E mE hE using fun l r : Grid e s => event_reader S v s z i j l.val r.val b
  refine ⟨{n | ∃ l r : Grid e s, l.val < r.val ∧ n ∈ E l r},?_,fun n hn => ?_⟩
  · exact test_exists fun l => test_exists fun r =>
      (test_const (l.val < r.val)).inter (mE l r)
  · simp only [mem_ofPred_eq,hE _ _ n hn,SomeHit]

/-- Test a rational weight by its logarithmic level. Nonpositive
rationals contribute zero under every choice of their tests. -/
private def tested (E : ℚ → Set Counts) (n : Counts) : ℝ≥0∞ :=
  ⨆ q : ℚ, (E q).indicator (fun _ => ENNReal.ofReal (q:ℝ)) n

private lemma tested_meas {E : ℚ → Set Counts} (mE : ∀ q, MeasurableSet (E q)) :
    Measurable (tested E) := by
  unfold tested
  exact Measurable.iSup fun q => measurable_const.indicator (mE q)

private lemma tested_eq {E : ℚ → Set Counts} {n : Counts} {w : ℝ}
    (hw : 0 ≤ w) (he : ∀ q : ℚ, 0 < (q:ℝ) → (n ∈ E q ↔ (q:ℝ) < w)) :
    (tested E n).toReal = w := by
  have hu : tested E n ≤ ENNReal.ofReal w := by
    unfold tested
    apply iSup_le
    intro q
    by_cases h : n ∈ E q
    · rw [indicator_of_mem h]
      apply ENNReal.ofReal_le_ofReal
      rcases le_or_gt (q:ℝ) 0 with hq|hq
      · exact hq.trans hw
      · exact ((he q hq).mp h).le
    · rw [indicator_of_notMem h]
      exact bot_le
  have hfin : tested E n ≠ ⊤ := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  refine le_antisymm ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq
    (ENNReal.toReal_ofReal hw)) (le_of_not_gt fun h => ?_)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn h
  have hpos : 0 < (q:ℝ) := ENNReal.toReal_nonneg.trans_lt hq
  have hl : ENNReal.ofReal (q:ℝ) ≤ tested E n := by
    unfold tested
    apply le_iSup_of_le q
    rw [indicator_of_mem ((he q hpos).mpr hq')]
  have g := ENNReal.toReal_mono hfin hl
  rw [ENNReal.toReal_ofReal hpos.le] at g
  exact hq.not_ge g

/-- Locality only uses equality of the strict tests on regular
records. The finite maximum is identified wherever it exists. -/
lemma reader (S : Scales) (v rate : ℝ) (e : Time) (s : ℝ) (z i j : ℤ)
    (hr : 0 < rate) (hb : 0 < S.B s) :
    ∃ Z : Counts → ℝ, Measurable Z ∧ (∀ n, 0 ≤ Z n) ∧
      (∀ n m, regular n → regular m →
        (∀ b, SomeHit S v e s z i j b n ↔ SomeHit S v e s z i j b m) → Z n = Z m) ∧
      ∀ n w, regular n → 0 ≤ w →
        (∀ b, SomeHit S v e s z i j b n ↔ Real.exp (rate * (b / S.B s)) < w) →
        Z n = w := by
  let level := fun q : ℚ => Real.log (q:ℝ) / rate * S.B s
  choose E mE hE using fun q : ℚ => someHit_reader S v e s z i j (level q)
  refine ⟨fun n => (tested E n).toReal,(tested_meas mE).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg,?_,?_⟩
  · intro n m hn hm hh
    apply congrArg ENNReal.toReal
    unfold tested
    apply iSup_congr
    intro q
    have hf : n ∈ E q ↔ m ∈ E q := (hE q n hn).trans ((hh _).trans (hE q m hm).symm)
    by_cases h : n ∈ E q
    · rw [indicator_of_mem h,indicator_of_mem (hf.mp h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (mt hf.mpr h)]
  · intro n w hn hw hh
    refine tested_eq hw fun q hq => ?_
    rw [hE q n hn,hh]
    dsimp only [level]
    rw [mul_div_cancel_right₀ _ hb.ne',mul_div_cancel₀ _ hr.ne',Real.exp_log hq]

end TetrominoDeposition.Sh.Upright.A2
