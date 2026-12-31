/-
Le Chen. Inward rounding and the integer reward at a limiting cut. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Target
public import TetrominoDeposition.Ring.DyadicBox.Grid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Returns

open Graphical Confined Box Lift

def tests (s t : Time) (f : Time → Time → Prop) : Prop :=
  ∀ k i j : ℕ, i ≤ j → j ≤ 2^k → f (grid s t k i) (grid s t k j)

lemma grid_end {s t : Time} (hst : s ≤ t) {k j : ℕ} (hj : j ≤ 2^k) :
    grid s t k j ≤ t := by
  refine (grid_mono s t k hj).trans_eq ?_
  rw [grid,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero),
    add_tsub_cancel_of_le hst]

/-- The earlier cut can equal a, since (a,d] already excludes that launch.
The later cut must strictly precede b. -/
lemma inward {s t a b : Time} (hs : s ≤ a) (hab : a ≤ b) (ht : b ≤ t) (k : ℕ)
    (hl : 2 * (((t:ℝ)-s)/2^k) < (b:ℝ)-a) :
    ∃ i j : ℕ, i ≤ j ∧ j ≤ 2^k ∧ a ≤ grid s t k i ∧ grid s t k j < b ∧
      (b:ℝ)-a ≤ (grid s t k j:ℝ) - grid s t k i + 2 * (((t:ℝ)-s)/2^k) := by
  let h := (t-s)/2^k
  have hst := hs.trans (hab.trans ht)
  have he : tick s h (2^k) = t := by
    rw [tick,Nat.cast_pow,Nat.cast_ofNat]
    unfold h
    rw [mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero),add_tsub_cancel_of_le hst]
  have hh : (h : ℝ) = ((t:ℝ)-s)/2^k := by
    rw [show h = (t-s)/2^k from rfl,NNReal.coe_div,NNReal.coe_sub hst,
      NNReal.coe_pow,NNReal.coe_ofNat]
  rw [← hh] at hl ⊢
  have hs' : s < b := hs.trans_lt (NNReal.coe_lt_coe.mp
    (by linarith only [hl, h.coe_nonneg]))
  obtain ⟨j,hj,hjb,hb⟩ := locate hs' (ht.trans_eq he.symm)
  rw [tick_succ] at hb
  obtain ⟨i,hai,hi⟩ : ∃ i, a ≤ tick s h i ∧ tick s h i ≤ a + h := by
    rcases hs.eq_or_lt with rfl|hs'
    · exact ⟨0,by rw [tick_zero],by rw [tick_zero]; exact le_self_add⟩
    obtain ⟨i,_,hi,ha⟩ := locate hs' ((hab.trans ht).trans_eq he.symm)
    exact ⟨i+1,ha,by rw [tick_succ]; exact add_le_add_left hi.le h⟩
  rw [← NNReal.coe_le_coe,NNReal.coe_add] at hi hb
  have hij : tick s h i < tick s h j := NNReal.coe_lt_coe.mp (by linarith only [hi,hb,hl])
  exact ⟨i,j,le_of_not_gt (fun hji => hij.not_ge (tick_mono s h hji.le)),hj.le,hai,hjb,
    show (b:ℝ)-a ≤ (tick s h j:ℝ) - tick s h i + 2*(h:ℝ) by linarith only [hi,hb]⟩

lemma inside {s t a b : Time} (hs : s ≤ a) (hab : a < b) (ht : b ≤ t)
    {v : ℝ} (hv : 0 ≤ v) (E : ℝ) :
    ∃ k i j : ℕ, i ≤ j ∧ j ≤ 2^k ∧ a ≤ grid s t k i ∧ grid s t k j < b ∧
      ∀ q : ℤ, v * ((grid s t k j : ℝ) - grid s t k i) - E ≤ q →
        v * ((b : ℝ) - a) - E ≤ q := by
  let r := v * ((b : ℝ) - a) - E
  have hg : 0 < r + 1 - (⌈r⌉:ℝ) := sub_pos.mpr (Int.ceil_lt_add_one r)
  have hm : Tendsto (fun k : ℕ => 2 * (((t:ℝ)-s)/2^k)) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)
    simpa only [mul_zero] using (h.const_div_atTop ((t:ℝ)-s)).const_mul 2
  have hm' := hm.const_mul v
  rw [mul_zero] at hm'
  obtain ⟨k,hl,hc⟩ := ((hm.eventually (gt_mem_nhds (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)))).and
    (hm'.eventually (gt_mem_nhds hg))).exists
  obtain ⟨i,j,hij,hj,hai,hjb,hlen⟩ := inward hs hab.le ht k hl
  refine ⟨k,i,j,hij,hj,hai,hjb,fun q hq => Int.ceil_le.mp ?_⟩
  have hc' : v * (2 * (((t:ℝ)-s)/2^k)) < r + 1 - (⌈r⌉:ℝ) := hc
  have hr : (⌈r⌉:ℝ) < (q:ℝ) + 1 := by
    unfold r at *
    linarith only [hc',mul_le_mul_of_nonneg_left hlen hv,hq]
  exact Int.lt_add_one_iff.mp (show ⌈r⌉ < q + 1 by exact_mod_cast hr)

end TetrominoDeposition.Ring.Returns
