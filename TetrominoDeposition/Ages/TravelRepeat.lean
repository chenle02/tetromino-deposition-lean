/-
Le Chen. Iterating two weights without assuming independence between them. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.TravelJoin
public import TetrominoDeposition.Ages.TravelSteps
public import TetrominoDeposition.Ages.TravelStart
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a r k K D w σ t L m A B : ℝ} {i j : ℤ}

lemma travel_repeat (h : LineInput.{v}) (hk : X.KernelInput) (hr : 0 ≤ r)
    (hc : 0 < k) (ht : 0 < t) (hD : 0 < D) (hw : 0 < w)
    (hs : X.TravelSteps u r σ k t L D w m) (n : ℕ) :
    X.TravelEstimate u r σ k t L D w m n := by
  induction n with
  | zero => exact travel_start hk ht hw hc hD u r σ L m
  | succ n ih =>
    intro A B
    have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hr
    obtain ⟨I,hi,hf,he,h₁,h₂,h₃,h₄⟩ := hs _ ha
    let S := Real.exp (t*((A-↑(n+1)*(σ*m))/w+↑(n+1)*(k/8)))
    let T := Real.exp (k/4*(↑(n+1)*L-B/D))
    let f (i : ℤ × ℤ) := Real.exp (t*(-σ*((i.1:ℝ)-m)/w-k/8))
    let g (i : ℤ × ℤ) := Real.exp (k/4*((r*X.speed u-X.travelValue u r i)/D-L))
    let H := fun i => S*f i+T*g i
    have hi' : Integrable (fun ω => f (I ω)) X.law := h₁
    have hj' : Integrable (fun ω => g (I ω)) X.law := h₃
    change X.law.real (X.travel 0 (↑(n+1)*r) u σ A B 0)ᶜ ≤ S+T
    rw [Nat.cast_succ,add_mul,one_mul]
    refine le_trans (travel_cost (g := H) h hk ha hr hi hf he
      ((hi'.const_mul S).add (hj'.const_mul T)) ?_) ?_
    · intro i
      refine (ih _ _).trans_eq ?_
      unfold H f g S T
      rw [← Real.exp_add,← Real.exp_add,Nat.cast_succ]
      congr 2 <;> ring
    unfold H
    rw [integral_add (hi'.const_mul S) (hj'.const_mul T),integral_const_mul,integral_const_mul]
    exact add_le_add (mul_le_of_le_one_right (Real.exp_pos _).le h₂)
      (mul_le_of_le_one_right (Real.exp_pos _).le h₄)

end Diagram

end TetrominoDeposition.Ages
