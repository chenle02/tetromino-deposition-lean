/-
Le Chen. I8a. Book, Chapter 20. Adapted from SQ1 Q9a, Sh/Spatial/CountReplay.lean.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountMove

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Positions

open Upright
open Upright.Spatial (sites count)
open Graphical Shells
open Anchor (pre post)
open BarTest (free band)
open IntegerContacts (Change)

variable {n m : Counts} {t r s u v y ℓ : Time} {w h : ℝ} {i z k : ℤ}
  {p : History} {K : ℕ}

open IntegerContacts (continuation SamePrefix continuation_eq_below)

lemma all_times (hp : PathMaxima) (hs : ScoreMaxima) (hn : good n) (hm : good m)
    (ch : Change n m u v z w) (huv : u ≤ v)
    (dn : ∀ j ∈ band z w, ¬ chain n u (K+1) j (Ioc u v))
    (dm : ∀ j ∈ band z w, ¬ chain m u (K+1) j (Ioc u v))
    {lo hi : ℝ} (hle : lo ≤ hi) (low : ∀ j ∈ band z w, lo ≤ continuation n u j)
    (high : ∀ j ∈ band z w, ∀ x : ℤ, |x-j| ≤ (K:ℤ) → continuation n u x ≤ hi) :
    ∀ a j, |continuation m a j - continuation n a j| ≤ hi + K - lo := by
  have pre : SamePrefix n m 0 u := fun a ha j => Classical.byContradiction fun he =>
    (ch a j he).1.1.not_ge ha.2
  have between (y : Time) (huy : u ≤ y) (hyv : y ≤ v) (j : ℤ) :
      |continuation m y j - continuation n y j| ≤ hi + K - lo := by
    refine Replay.continuation_close (S := band z w) hp hs hn hm huy pre ?_ ?_ ?_ hle low high j
    · exact fun i he x _ => Classical.byContradiction fun hne => he (ch x i hne).2
    · exact fun i he h => dn i he (chain_mono h (Ioc_subset_Ioc_right hyv))
    · exact fun i he h => dm i he (chain_mono h (Ioc_subset_Ioc_right hyv))
  intro a j
  rcases le_total a u with ha|ha
  · rw [continuation_eq_below hp hs hm hn ch.symm ha,sub_self,abs_zero]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  rcases le_total a v with ht|ht
  · exact between _ ha ht j
  have e : SamePrefix n m v a := fun x hx i => Classical.byContradiction fun he =>
    hx.1.not_ge (ch x i he).1.2
  exact e.continuation_abs hp hs hn hm (between _ huv le_rfl) ht le_rfl j

end TetrominoDeposition.Sh.UprightSpatial.Positions
