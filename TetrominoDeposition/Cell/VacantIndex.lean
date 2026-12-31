/-
Le Chen. Adaptive reassignment on a finite interval of line clocks, with the ranks of the launches
on a ring of L sites (`Ring.sites`, `Ring.anchor`). The competition argument follows the suggestion
described in S:power-competition (Book, Chapter 13), from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FiniteReassignmentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {d : ℤ} {L : ℕ} [NeZero L] {p : Race} {m : ℕ}

omit [NeZero L] in
lemma box_assign_inside {k : ℤ} (h₁ : d ≤ k+1) (h₂ : k+1 < d+L) :
    boxAssign d L k = assign k := by
  funext z
  cases z with
  | none =>
    simp only [boxAssign,assign]
    omega
  | some _ => rfl

omit [NeZero L] in
lemma box_send_inside (h₁ : d ≤ p.cut+1) (h₂ : p.cut+1 < d+L) (z : Launch) :
    boxSend d L p z = send p z := by
  rcases z with ⟨_|i,e⟩
  · simp only [boxSend,box_assign_inside h₁ h₂,send]
  · rfl

omit [NeZero L] in
lemma moved_inside {w : List Launch} (h : inside d L p w) :
    moved d L p w = lineWord p w := by
  induction w generalizing p with
  | nil => rfl
  | cons z w ih =>
    have ⟨h₁,h₂⟩ := h [] z w rfl
    have ht : inside d L (send p z) w := by
      intro u a v e
      exact h (z::u) a v (by rw [e]; rfl)
    simp only [List.foldl_nil] at h₁ h₂
    rw [moved,lineWord,box_send_inside h₁ h₂,box_assign_inside h₁ h₂,ih ht]

lemma box_at (d k : ℤ) (z : Label L) :
    boxAssign d L k (decode d z).1 =
      assign (max d (min (k+1) (d+L-1))-1) (decode d z).1 := by
  have hl := NeZero.pos L
  by_cases h : z.1.val+1 < L
  · simp only [decode,ite_eq_left h,boxAssign,assign,imageSite]
    split_ifs <;> omega
  · simp only [decode,ite_eq_right h,boxAssign,assign,sub_add_cancel]

lemma decode_inj (d : ℤ) : Injective (decode (L := L) d) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ e
  have hx := x.val_lt
  have hy := y.val_lt
  simp only [decode,Prod.mk.injEq] at e
  congr 1
  · apply ZMod.val_injective
    rcases e with ⟨e,_⟩
    split_ifs at e <;> simp only [Option.some.injEq] at e <;> omega
  · exact e.2

def reroute (d : ℤ) (p : Race) (z : Label L) : Label L :=
  (↑(boxAssign d L p.cut (decode d z).1 - d),z.2)

lemma reroute_at (d : ℤ) (p : Race) (z : Label L) :
    locateLabel d (reroute d p z) = (boxAssign d L p.cut (decode d z).1,z.2) := by
  have r : 0 ≤ boxAssign d L p.cut (decode d z).1 - d ∧
      boxAssign d L p.cut (decode d z).1 - d < (L : ℤ) := by
    have hl := NeZero.pos L
    by_cases h : z.1.val+1 < L
    · simp only [decode,ite_eq_left h,boxAssign,imageSite]
      split <;> omega
    · simp only [decode,ite_eq_right h,boxAssign]
      omega
  simp only [locateLabel,reroute,ZMod.val_intCast,Int.emod_eq_of_lt r.1 r.2,
    add_sub_cancel]

end Competition

end TetrominoDeposition.Cell
