/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.RespectSlots

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {p : ParentHistory} {n : Counts} {K L : Bits} {r T v : Time}
  {u : ℝ} {J A D : List Slot} {z : Slot} {Λ : Finset ℤ}
  {x : TrialField} {δ : unitInterval}

lemma count_slots (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (hJ : J = A ++ D)
    (hout : ∀ i, i ∉ J → keepMask x i = K i)
    (y : State) (hy : y.past = (A.map (keepMask x)).reverse) :
    (run δ false (D.map (slotRule u r T p J K)) y (D.map x)).eligible =
      y.eligible + eligibleCount u r T p D (keepMask x) := by
  induction D generalizing A y with
  | nil => simp [eligibleCount,run]
  | cons z D ih =>
    let e := slotRule u r T p J K z
    let y' := advance δ e y (keepMask x z)
    have he : J = (A ++ [z]) ++ D := by simp [hJ]
    have hy' : y'.past = ((A ++ [z]).map (keepMask x)).reverse := by
      simp [y',advance,hy]
    have hr : e y.past = slotEligible u r T p (keepMask x) z := by
      rw [hy]
      exact h.rule hp hJ hout _
    simp only [List.map_cons,run,Bool.false_and,Bool.or_false]
    refine (ih he y' hy').trans ?_
    change y.eligible + (if e y.past then 1 else 0) + _ = _
    rw [hr]
    cases hc : slotEligible u r T p (keepMask x) z <;>
      simp [eligibleCount,hc]
    omega

lemma ordinary_eligible (h : chronology Λ r T p.1.1 J) (hp : good p.1.1)
    (δ : unitInterval) (u : ℝ) (x : TrialField) :
    let K := exteriorMask J (keepMask x)
    (run δ false (J.map (slotRule u r T p J K)) initial (J.map x)).eligible =
      eligibleCount u r T p J (keepMask x) := by
  intro K
  exact (count_slots h hp δ u (x:=x) (A:=[]) (D:=J) (K:=K) rfl
    (fun _ he => by simp [K,exteriorMask,he]) initial rfl).trans (Nat.zero_add _)

end TetrominoDeposition.Cell
