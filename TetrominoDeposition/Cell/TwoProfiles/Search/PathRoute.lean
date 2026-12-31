/-
Le Chen. The backward path of safe steps carries one route over all windows. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.TwoProfiles.Search.Coins
public import TetrominoDeposition.Cell.PassageSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

variable {F : Catalogue × ℝ → ℤ × ℤ} {s : Time} {g h : ℤ × ℤ → ℝ}

/-- The positions do not depend on what is summed along the path. -/
lemma path_fst (F : Catalogue × ℝ → ℤ × ℤ) (s : Time) (g h : ℤ × ℤ → ℝ) (j : ℕ)
    (x : Catalogue) (u : Fin j → ℝ) (y : ℤ) :
    (pathFrom F s g j x u y).1 = (pathFrom F s h j x u y).1 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => simp only [pathFrom, ih (resumeAt s x) (coinSplit j u).2]

/-- Summing a multiple of the displacement gives the multiple of the total. -/
lemma path_displacement (F : Catalogue × ℝ → ℤ × ℤ) (s : Time) (a : ℝ) (j : ℕ)
    (x : Catalogue) (u : Fin j → ℝ) (y : ℤ) :
    (pathFrom F s (fun zq => a * zq.1) j x u y).2 =
      a * ((pathFrom F s (fun zq => a * zq.1) j x u y).1 - y) := by
  induction j generalizing x with
  | zero => simp [pathFrom]
  | succ j ih =>
    simp only [pathFrom, ih (resumeAt s x) (coinSplit j u).2]
    push_cast
    ring

/-- On good clocks the path from y through j windows ends at a start with a
route to y. If each step earns at least K minus h, the route earns at least
j K minus the accumulated sum of h. -/
lemma path_route {K : ℝ} (hh : ∀ zq : ℤ × ℤ, K ≤ (zq.2 : ℝ) + h zq) (j : ℕ)
    (x : Catalogue) (hn : good x.1) (u : Fin j → ℝ) (y : ℤ) :
    ∃ a ∈ weightsAt x.1 x.2 0 ((j : Time) * s) (pathFrom (safeStep F s) s h j x u y).1 y,
      (j : ℝ) * K ≤ a + (pathFrom (safeStep F s) s h j x u y).2 := by
  induction j generalizing x with
  | zero =>
    have hs := passage_stay (b := x.2) (y := y) hn (le_refl (0 : Time))
    obtain ⟨a, ha, hw⟩ := optimal_weight hn (le_refl (0 : Time))
      (ne_bot_of_gt ((WithBot.bot_lt_coe 0).trans_le hs))
    rw [ha] at hs
    have h0 : (0 : ℝ) ≤ a := by exact_mod_cast hs
    refine ⟨a, ?_, ?_⟩
    · simpa [pathFrom] using hw
    · simpa [pathFrom] using h0
  | succ j ih =>
    obtain ⟨a, ha, hK⟩ := ih (resumeAt s x) (resume_good (b := x.2) hn s) (coinSplit j u).2
    set p := pathFrom (safeStep F s) s h j (resumeAt s x) (coinSplit j u).2 y with hp
    set zq := safeStep F s (shiftCat p.1 x, (coinSplit j u).1) with hzq
    have e : pathFrom (safeStep F s) s h (j+1) x u y = (p.1 + zq.1, p.2 + h zq) := rfl
    have ha' := weights_resume (b := x.2) hn s ((j : Time) * s) ha
    obtain ⟨a', hw, hq⟩ := safeStep_route (F := F) (s := s)
      (shiftCat p.1 x, (coinSplit j u).1) (good_shift hn p.1)
    have hw' := weights_unshift x hw
    have hle : s ≤ s + (j : Time) * s := le_self_add
    have b1 := best_weight hn (zero_le (a := s)) hw'
    have b2 := best_weight hn hle ha'
    have hj := (add_le_add b1 b2).trans (join_bound hn (zero_le (a := s)) hle)
    obtain ⟨w, hwp, hwm⟩ := optimal_weight hn ((zero_le (a := s)).trans hle)
      (ne_bot_of_gt ((WithBot.bot_lt_coe (a' + a)).trans_le (by
        rw [WithBot.coe_add]; exact hj)))
    rw [hwp, ← WithBot.coe_add, WithBot.coe_le_coe] at hj
    have hj' : (a' : ℝ) + a ≤ w := by exact_mod_cast hj
    have hq' : (zq.2 : ℝ) ≤ a' := by exact_mod_cast hq
    have ht : ((j+1 : ℕ) : Time) * s = s + (j : Time) * s := by push_cast; ring
    rw [e, ht]
    refine ⟨w, ?_, ?_⟩
    · rw [add_comm p.1]; exact hwm
    · have := hh zq
      push_cast
      linarith

end TetrominoDeposition.Cell.TwoProfiles
