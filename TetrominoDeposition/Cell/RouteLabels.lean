/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.VacantIndex
public import TetrominoDeposition.Cell.ImageLabel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race} {m : ℕ}
lemma reroute_inj (d : ℤ) (p : Race) : Injective (reroute (L := L) d p) := by
  intro x y e
  have eq := congrArg (locateLabel d) e
  rw [reroute_at d p,reroute_at d p,box_at,box_at,Prod.mk.injEq] at eq
  exact decode_inj d (Prod.ext ((assign_bij _).1 eq.1) eq.2)

def travel (d : ℤ) {L : ℕ} [NeZero L] : ∀ {m : ℕ}, Race → (Fin m → Label L) → Fin m → Label L
  | 0, _, x => x
  | _+1, p, x =>
    Fin.cons (reroute d p (x 0))
      (travel d (boxSend d L p (decode d (x 0))) (fun i => x i.succ))

lemma travel_head (d : ℤ) (p : Race) (x : Fin (m+1) → Label L) :
    travel d p x 0 = reroute d p (x 0) := by rw [travel, Fin.cons_zero]

lemma travel_tail (d : ℤ) (p : Race) (x : Fin (m+1) → Label L) (i : Fin m) :
    travel d p x i.succ =
      travel d (boxSend d L p (decode d (x 0))) (fun j => x j.succ) i := by rw [travel,Fin.cons_succ]

lemma travel_inj (d : ℤ) (p : Race) : Injective (travel (L := L) (m := m) d p) := by
  induction m generalizing p with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ m ih =>
    intro x y he
    have hz := congrFun he 0
    rw [travel_head,travel_head] at hz
    have f := reroute_inj d p hz
    have g : (fun i : Fin m => x i.succ) = fun i => y i.succ := by
      apply ih (boxSend d L p (decode d (x 0)))
      funext i
      rw [← travel_tail,he,travel_tail,f]
    funext i
    exact Fin.cases f (congrFun g) i

end Competition

end TetrominoDeposition.Cell
