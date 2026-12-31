/-
Le Chen. Recover both endpoint layers from ordinary dyadic windows. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.ReaderWindow
public import TetrominoDeposition.Ring.DyadicBox.Extend
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Confined

/-- Use all pairs of endpoints at each level, including coincident endpoints. -/
def gridTest (J : Set ℤ) (s t : Time) (v d E : ℝ) : Set Data :=
  {D | ∀ k i j : ℕ, i ≤ j → j ≤ 2^k →
    D ∈ paidTest J v d E (grid s t k i) (grid s t k j)}

lemma gridTest_meas (J : Set ℤ) (s t : Time) (v d E : ℝ) :
    MeasurableSet (gridTest J s t v d E) := by
  unfold gridTest
  exact test_forall fun k => test_forall fun i => test_forall fun j =>
    test_imp (test_const _) (test_imp (test_const _)
      (paidTest_meas J v d E (grid s t k i) (grid s t k j)))

private lemma grid_le_end {s t : Time} (hst : s ≤ t) {k j : ℕ} (hj : j ≤ 2^k) :
    grid s t k j ≤ t := by
  refine (grid_mono s t k hj).trans_eq ?_
  rw [grid,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero),
    add_tsub_cancel_of_le hst]

private lemma extra_tends_zero (s t : Time) (v : ℝ) :
    Tendsto (fun k : ℕ => 2*v*(((t-s)/2^k : Time) : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
  simpa only [NNReal.coe_div,NNReal.coe_pow,NNReal.coe_ofNat,mul_zero] using
    (h.const_div_atTop ((t-s : Time) : ℝ)).const_mul (2*v)

/-- Rounding outwards preserves the visited set and cannot decrease the
raw reward. Only the extra centring needs to be sent to zero. -/
lemma gridTest_iff (J : Set ℤ) (s t : Time) (hst : s ≤ t) (v d E : ℝ) (hv : 0 ≤ v)
    (n : Counts) (m : Cell.Bits) (hn : regular n) :
    localData J s t id n m ∈ gridTest J s t v d E ↔ allSubintervals J s t v d E n m := by
  constructor
  · intro h a b hs hab ht w hi ho hw x y q V hV hseg
    have hz : (q : ℝ) - v * ((b : ℝ) - a) - (E - d * |(x : ℝ) - y|) ≤ 0 := by
      apply ge_of_tendsto (extra_tends_zero s t v)
      filter_upwards with k
      obtain ⟨i,j,hij,hj,hsi,hia,hstrict,hbj,hlen⟩ := round_grid k hs hab ht
      obtain ⟨r,hr,full⟩ := extend_segment hn hia hab hbj hi ho
        (fun ha => hstrict (hw ha).1) hseg
      have hpaid := (paidTest_iff hsi (grid_le_end hst hj) J v d E n m hn).mp (h k i j hij hj)
      have hbound := bound.shorten hv hr _ hlen (hpaid x y r V hV full)
      unfold bound at hbound
      linarith only [hbound]
    exact sub_nonpos.mp hz
  · intro h k i j hij hj
    have hs : s ≤ grid s t k i := le_self_add
    have ht := grid_le_end hst hj
    apply (paidTest_iff hs ht J v d E n m hn).mpr
    intro x y q V hV hr
    exact h _ _ hs (grid_mono s t k hij) ht (Ioc (grid s t k i) (grid s t k j))
      (fun _ hz => ⟨hz.1,hz.2.le⟩)
      (fun _ hz => ⟨hz.1.le,hz.2⟩) (Ioc_subset_Ioc hs ht) x y q V hV
      ((segment_ordinary _ _ _ _ _ _ _ _).mpr hr)

end TetrominoDeposition.Ring.Box
