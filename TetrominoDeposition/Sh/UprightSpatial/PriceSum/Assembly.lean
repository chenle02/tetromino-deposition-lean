/-
Le Chen. I8c. Integer telescoping and the bound on the sum of prices. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.PriceSum.Offers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Sh.UprightSpatial.Price

open Graphical Upright Gaussian

universe u

lemma telescope (Y : ℤ → ℝ) (m : ℕ) (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc (1:ℤ) ((m:ℤ)-1), (Y (j+1) - Y j) = Y m - Y 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have he : Finset.Icc (1:ℤ) (((m+1:ℕ):ℤ)-1) =
        insert (m:ℤ) (Finset.Icc 1 ((m:ℤ)-1)) := by
      ext x
      simp only [Finset.mem_Icc,Finset.mem_insert]
      omega
    rw [he,Finset.sum_insert (by rw [Finset.mem_Icc]; omega),ih,Nat.cast_succ]
    ring

end TetrominoDeposition.Sh.UprightSpatial.Price

namespace TetrominoDeposition.Sh

open Upright UprightSpatial.Price

/-- I8c of L:sh-i8. The constant is independent of the list, the offers
and the horizon, including the empty sum at m = 1. -/
theorem uprightPriceSum.{u} : UprightPriceSum.{u} := by
  intro hf hp
  obtain ⟨K,hK⟩ := moments hf
  obtain ⟨C,hC,hos⟩ := UprightSpatial.Price.oscillation.{u} K
  refine ⟨2*C,by positivity,?_⟩
  intro Ω _ P _ N hn H hH m hm A hA f hs
  let Y (j : ℤ) := ∫ ω, flatGap N H A hA f j ω ^ 2 ∂P
  have he : 2 * (∑ j ∈ Finset.Icc (1:ℤ) ((m:ℤ)-1), xj P N H A hA f j) = Y m - Y 1 := by
    rw [Finset.mul_sum,← telescope Y m hm]
    refine Finset.sum_congr rfl fun j hj => (hp Ω P N hn H hH A hA f j ?_).2
    exact fun i hi => lt_of_le_of_lt (Finset.mem_Icc.mp (hs hi)).2
      (lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hj).1)
  have hb : Y m - Y 1 ≤ 4*C*m := endpoint hos hn (hK Ω P N hn H hH) hm hA f hs
  linarith only [he,hb]

end TetrominoDeposition.Sh
