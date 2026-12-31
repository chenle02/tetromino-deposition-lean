/-
Le Chen. Finiteness and measurability of the experiment for the upright bar. Statements only.
The facts on scores, winners and the meeting are for any marks, random or not, on clocks that
are good on a measurable set `S`. The facts on `barFamily` are EDGE-FIRST ONLY, as in
T:sh-order. Book, Chapter 20 (E:sh-bar-I) for the model, for the use ("the finite searches
stabilize", "joint measurability"). One-cell versions: `ws_isGreatest`, `pvalW_all`, `mABotW`,
`mJBotW` (Exchange/PriceTable/ WbMeas.lean); the lemmas of Exchange/PriceTable/PosMeas.lean;
`reach_meas_reg`, `steps_meas_reg` (SizesMeas.lean), `counted_meas` (CountedMeas.lean),
`meeting_nonneg_reg`, `sizes_reg` (EasyReg.lean). `WbMeas S F` is the structure of a
measurable model on `S` of a value that may be `⊥`. The measurability of the prices and of the
insertions is the matter of units 7 and 8.
-/
module

public import TetrominoDeposition.Bar.SampleDefs
public import TetrominoDeposition.Exchange.PriceTable.WbMeas

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Exchange.PriceTable (WbMeas)

universe u

/-- On good clocks the free continuation is attained, and no best total is vacant. -/
def ScoresAttained : Prop :=
  ∀ (n : Counts) (m : Marks), good n →
    (∀ (r : Time) (y : ℤ), IsGreatest (range fun x : ℤ => pval n m 0 r x y) (hMax n m r y)) ∧
    ∀ (hor : Time) (l : Ordered.Offers),
      (∀ i, sMax n m hor i ≠ ⊥) ∧ mABot n m hor l ≠ ⊥ ∧ mJBot n m hor l ≠ ⊥

/-- At each time before the horizon the winning sites are finitely many, there is one, and each
is reached from the list or from the singleton. -/
def WinnersFinite : Prop :=
  ∀ (n : Counts) (m : Marks), good n → ∀ (s hor : Time), s ≤ hor → ∀ l : Ordered.Offers,
    (winSitesA n m hor l s).Finite ∧ (winSitesA n m hor l s).Nonempty ∧
    (winSitesJ n m hor l s).Finite ∧ (winSitesJ n m hor l s).Nonempty ∧
    (∀ w ∈ winSitesA n m hor l s, ∃ k : Fin l.size, passage n m s hor w (l.site k) ≠ ⊥) ∧
    ∀ w ∈ winSitesJ n m hor l s, passage n m s hor w l.j ≠ ⊥

/-- The path rewards and the two best totals have measurable models. -/
def ScoresMeas : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (N : Ω → Counts) (M : Ω → Marks) (S : Set Ω),
    Measurable N → Measurable M → MeasurableSet S → (∀ ω ∈ S, good (N ω)) →
    (∀ (s t : Time) (x y : ℤ), Nonempty (WbMeas S fun ω => pval (N ω) (M ω) s t x y)) ∧
    ∀ (hor : Time) (l : Ordered.Offers),
      Nonempty (WbMeas S fun ω => mABot (N ω) (M ω) hor l) ∧
      Nonempty (WbMeas S fun ω => mJBot (N ω) (M ω) hor l)

/-- The winning sites, the event that the rightmost ones agree, and the meeting are
measurable. -/
def WinnersMeas : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (N : Ω → Counts) (M : Ω → Marks) (S : Set Ω),
    Measurable N → Measurable M → MeasurableSet S → (∀ ω ∈ S, good (N ω)) →
    ∀ l : Ordered.Offers,
      (∀ (hor s : Time) (w : ℤ),
        MeasurableSet {ω | ω ∈ S ∧ w ∈ winSitesA (N ω) (M ω) hor l s} ∧
        MeasurableSet {ω | ω ∈ S ∧ w ∈ winSitesJ (N ω) (M ω) hor l s}) ∧
      (∀ hor s : Time, s ≤ hor →
        MeasurableSet {ω | ω ∈ S ∧ posA (N ω) (M ω) hor l s = posJ (N ω) (M ω) hor l s}) ∧
      ∀ horReal : ℝ,
        MeasurableSet {ω | ω ∈ S ∧ MeetBy (N ω) (M ω) horReal.toNNReal horReal l}

/-- The easy fields of the family: the meeting, the two sizes and the counted pairs. -/
def FamilyMeas : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ good →
    ∀ (n : ℕ) (l : Ordered.Offers),
      let s := (barFamily N W ζ g good).sample n l
      MeasurableSet s.meets ∧ (∀ D, MeasurableSet (s.counted D)) ∧
      Measurable s.reach ∧ Measurable s.steps ∧
      (∀ o ω, 0 ≤ s.meeting o ω) ∧ ∀ ω, 0 ≤ s.reach ω ∧ 0 ≤ s.steps ω

end TetrominoDeposition.Bar
