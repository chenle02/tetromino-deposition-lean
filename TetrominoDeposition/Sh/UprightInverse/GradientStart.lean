/-
Le Chen. I9, L:sh-i9, Chapter 20. Adapted from Sh/InverseScale/GradientStart.lean for the
bar with move reward 3/4.
-/
module

public import TetrominoDeposition.Sh.UprightInverse.Flat
public import TetrominoDeposition.Sh.UprightScales.Ordered
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set
open scoped NNReal

namespace TetrominoDeposition.Sh.Upright.Inverse

open Graphical Cell

variable {n : Counts} {T : Time} {y z : ℤ} {m : ℕ} {v w : List ℤ}

/-- The best score between the ends of a path is at least its reward. -/
lemma best_of_route (hn : good n)
    (h : ∃ q, Route n (marks full) 0 y (Ioc 0 T) w z q) :
    ∃ p : ℝ, best (3/4) n full 0 T z y = ↑p ∧ reward (3/4) w ≤ p := by
  have hT : (0 : Time) ≤ T := bot_le
  have h₁ := le_best (ρ := (3/4)) (b := full) (s := 0) (t := T) (x := z) (y := y) hn hT
    ⟨w, h, rfl⟩
  obtain ⟨p, hp, _⟩ := optimal hn hT (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le h₁))
  rw [hp, WithBot.coe_le_coe] at h₁
  exact ⟨p, hp, h₁⟩

/-- Paths from the outputs 0 and m with inputs in reversed order give one input for both
outputs. Each loss is at most the sum of the two losses. -/
lemma common_start (hn : good n)
    (h₁ : ∃ q, Route n (marks full) 0 0 (Ioc 0 T) v (0 + v.sum) q)
    (h₂ : ∃ q, Route n (marks full) 0 m (Ioc 0 T) w (m + w.sum) q)
    (hx : (m : ℤ) + w.sum ≤ 0 + v.sum) :
    let d := (flat n T 0 - reward (3/4) v) + (flat n T m - reward (3/4) w)
    ∃ x : ℤ, (∃ p : ℝ, best (3/4) n full 0 T x 0 = ↑p ∧ flat n T 0 - p ≤ d) ∧
      ∃ p : ℝ, best (3/4) n full 0 T x m = ↑p ∧ flat n T m - p ≤ d := by
  have hT : (0 : Time) ≤ T := bot_le
  obtain ⟨p, hp, lp⟩ := best_of_route hn h₁
  obtain ⟨q, hq, lq⟩ := best_of_route hn h₂
  obtain ⟨c, e, hc, he, le⟩ :=
    UprightScales.exchange_best hn hT (Int.natCast_nonneg m) hx hp hq
  have top (i x : ℤ) (a : ℝ) (h : best (3/4) n full 0 T x i = ↑a) : a ≤ flat n T i := by
    have := (UprightScales.run_best (3/4) full hn hT 0 i).1 x a h
    simpa [flat] using this
  have t₁ := top _ _ _ hp
  have t₂ := top _ _ _ he
  refine ⟨_, ⟨c, hc, ?_⟩, q, hq, ?_⟩ <;> linarith

/-- The variation of the difference of two profiles over the outputs from 0 to m. -/
theorem variation_le (hn : good n)
    (h₁ : ∃ q, Route n (marks full) 0 0 (Ioc 0 T) v (0 + v.sum) q)
    (h₂ : ∃ q, Route n (marks full) 0 m (Ioc 0 T) w (m + w.sum) q)
    (hx : (m : ℤ) + w.sum ≤ 0 + v.sum) :
    ∃ x : ℤ, ∀ F : Profile ℝ,
      let U := fun i : ℕ => run (3/4) n full 0 F T i - flat n T i
      (∑ i ∈ Finset.range m, |U (i + 1) - U i|) ≤ U 0 + U m - 2 * F x +
        4 * ((flat n T 0 - reward (3/4) v) + (flat n T m - reward (3/4) w)) := by
  obtain ⟨x, h₀, hm⟩ := common_start hn h₁ h₂ hx
  exact ⟨x, fun F => UprightScales.run_variation hn bot_le F m _ h₀ hm⟩

end TetrominoDeposition.Sh.Upright.Inverse
