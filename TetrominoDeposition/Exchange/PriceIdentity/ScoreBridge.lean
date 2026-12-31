/-
Le Chen. Bridge between the G02 line score S (lineScore at slope zero on the
initial window) and PriceSample.sMax on good clocks.
-/
module

public import TetrominoDeposition.Exchange.PriceTable.PosMeas
public import TetrominoDeposition.Cell.BlockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell PriceTable

lemma pval_eq_coe_iff (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) (r : ℝ) :
    PriceSample.pval n b s t x y = (↑r : WithBot ℝ) ↔
      ∃ q : ℤ, passage n (marks b) s t x y = ↑q ∧ (q : ℝ) = r := by
  rw [WbMeas.pval_eq_wbmap]
  cases h : passage n (marks b) s t x y with
  | bot => simp
  | coe q => simp

lemma lineScore_eq_sMax_unbot {n : Counts} {b : Bits} {hor : Time} (hn : good n)
    (i : ℤ) :
    lineScore n (marks b) i (initialWindow hor) .output 0 =
      WithBot.unbotD 0 (PriceSample.sMax n b hor i) := by
  have hst : (0 : Time) ≤ hor := bot_le
  obtain ⟨U, hC, hU⟩ := Cell.passageComposition
  obtain ⟨-, -, -, hmax, -⟩ := (hU n hn (marks b)).2 0 hor bot_le i
  have hIsG := WbMeas.ws_isGreatest (b := b) hn hst (hmax (fun _ : ℤ => 0))
  let Q : Set ℝ := {r : ℝ | ∃ y : ℤ, PriceSample.pval n b 0 hor y i = (↑r : WithBot ℝ)}
  let U0 : ℝ := U n (marks b) 0 (fun _ : ℤ => 0) hor i
  have hsmax : PriceSample.sMax n b hor i = (↑U0 : WithBot ℝ) := hIsG.csSup_eq
  have hQG : IsGreatest Q U0 := by
    constructor
    · obtain ⟨y, hy⟩ := hIsG.1
      exact ⟨y, hy⟩
    · intro r hr
      obtain ⟨y, hy⟩ := hr
      have hle : (↑r : WithBot ℝ) ≤ (↑U0 : WithBot ℝ) := by
        rw [← hy]
        exact hIsG.2 (Set.mem_range_self y)
      exact WithBot.coe_le_coe.mp hle
  have hW : pay .output 0 '' choices n (marks b) i (initialWindow hor) .output = Q := by
    ext r
    constructor
    · rintro ⟨⟨o, q⟩, hpass, hpay⟩
      simp only [choices, EndFixed.start, EndFixed.finish, initialWindow, Set.mem_ofPred_eq] at hpass
      have hqr : (q : ℝ) = r := by simpa [pay, EndFixed.start, EndFixed.finish] using hpay
      simp only [Q, Set.mem_ofPred_eq]
      refine ⟨i + o, ?_⟩
      rw [pval_eq_coe_iff]
      exact ⟨q, by simpa [show i + o = i + o from rfl] using hpass, hqr⟩
    · intro hr
      simp only [Q, Set.mem_ofPred_eq] at hr
      obtain ⟨y, hy⟩ := hr
      rw [pval_eq_coe_iff] at hy
      obtain ⟨q, hqpass, hqr⟩ := hy
      refine ⟨(y - i, q), ?_, ?_⟩
      · simp only [choices, EndFixed.start, EndFixed.finish, initialWindow, Set.mem_ofPred_eq]
        rw [show i + (y - i) = y by ring]
        exact hqpass
      · simp only [pay, EndFixed.start, EndFixed.finish]
        rw [hqr]
        ring
  unfold lineScore
  rw [hW, hQG.csSup_eq, hsmax]
  simp [U0]

lemma sMax_eq_lineScore_coe {n : Counts} {b : Bits} {hor : Time} (hn : good n)
    (i : ℤ) :
    PriceSample.sMax n b hor i =
      (↑(lineScore n (marks b) i (initialWindow hor) .output 0) : WithBot ℝ) := by
  have h1 := lineScore_eq_sMax_unbot (b := b) (hor := hor) hn i
  have h2 := PriceTable.sMax_ne_bot_of_good (b := b) (hor := hor) hn i
  cases hs : PriceSample.sMax n b hor i with
  | bot => exact absurd hs h2
  | coe r =>
      rw [hs] at h1
      simp only [WithBot.unbotD_coe] at h1
      rw [← h1]

end TetrominoDeposition.Exchange.PriceIdentity
