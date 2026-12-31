/-
Le Chen. Each paid site belongs to a single-source search. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PairedContactsEndTarget
public import TetrominoDeposition.Cell.FixedCountClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply FlatIncrements Competition

universe u

namespace PairedEnd

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {m : Counts} {s t : Time} {y a i : ℤ} {h : ℝ}

lemma own_best (hm : good m) (hst : s ≤ t) (b : Marks) (y i : ℤ) :
    right m b t s y i + (rest m b s i : Value) ≤ (rest m b t y : Value) := by
  have g := lineBoard_value hm hst b y 0 (rest m b s)
  rw [← rest_flow hm, ← flow_comp reads_real hm b Competition.flat
    (show (0:Time) ≤ s from bot_le) hst, rest_flow hm, rest_flow hm, zero_add] at g
  simpa [lineBoard, right] using evaluates_le g i

/-- Weak inequalities retain ties within either family. -/
lemma near_le (hm : good m) (hst : s ≤ t) (b : Marks) (y a : ℤ) (h : ℝ) :
    near m b t s y a h ≤
      FixedCount.count m b t s 0 h + FixedCount.count m b t s y h := by
  have hf := (FixedCount.sites_finite hm hst b 0 h).union
    (FixedCount.sites_finite hm hst b y h)
  refine (ncard_le_ncard ?_ hf).trans (Set.ncard_union_le _ _)
  intro i hi
  simp only [mem_ofPred_eq, total, joint, max_add, le_max_iff] at hi
  have h0 : rest m b t 0 ≤ best m b t y a := le_max_left _ _
  have hy : (a:ℝ) + rest m b t y ≤ best m b t y a := le_max_right _ _
  rcases hi with hi | hi
  · exact Or.inl ((WithBot.coe_le_coe.mpr (sub_le_sub h0 (le_refl h))).trans hi)
  · right
    change ((rest m b t y - h : ℝ) : Value) ≤ _
    rcases eq_or_ne (right m b t s y i) ⊥ with he | he
    · rw [he, WithBot.bot_add, WithBot.bot_add] at hi
      exact absurd hi (not_le.mpr (WithBot.bot_lt_coe _))
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp he
    rw [← hv, ← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe] at hi
    rw [← hv, ← WithBot.coe_add, WithBot.coe_le_coe]
    linarith

/-- Both boundary totals force the price within h of the flat increment. -/
lemma price_range (hm : good m) (hst : s ≤ t) (B : Bits) (hy : 1 ≤ y)
    (hc : Contact m (marks B) t s y a h) :
    |(a:ℝ) - (rest m (marks B) t 0 - rest m (marks B) t y)| ≤ h := by
  let k := cut m (marks B) t s y a
  have hk := left_half_line hm hst B y hy a
  have hl : right m (marks B) t s y k + ((a:ℝ) : Value) ≤ left m (marks B) t s k := by
    rcases hk.1 with ⟨v, hv, he⟩ | ⟨_, he, hf⟩
    · exact he.trans_eq hv.symm
    · change left m (marks B) t s k = ⊥ at he
      change right m (marks B) t s y k = ⊥ at hf
      rw [he, hf, WithBot.bot_add]
  have hr : left m (marks B) t s (k+1) ≤ right m (marks B) t s y (k+1) + ((a:ℝ) : Value) := by
    by_contra! hu
    obtain ⟨v, hv⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hu)
    have hg : k+1 ≤ k := hk.2 (Or.inl ⟨v, hv.symm, hu.le.trans_eq hv.symm⟩)
    omega
  have hL := hc.1
  have hR := hc.2
  rw [total, joint, max_eq_left hl] at hL
  rw [total, joint, max_eq_right hr, add_right_comm] at hR
  have l := WithBot.coe_le_coe.mp (hL.trans (own_best hm hst (marks B) 0 k))
  have r := hR.trans (add_le_add_left (own_best hm hst (marks B) y (k+1)) _)
  rw [← WithBot.coe_add, WithBot.coe_le_coe] at r
  have h0 : rest m (marks B) t 0 ≤ best m (marks B) t y a := le_max_left _ _
  have h1 : (a:ℝ) + rest m (marks B) t y ≤ best m (marks B) t y a := le_max_right _ _
  rw [abs_le]
  constructor <;> linarith

end PairedEnd

end TetrominoDeposition.Cell
