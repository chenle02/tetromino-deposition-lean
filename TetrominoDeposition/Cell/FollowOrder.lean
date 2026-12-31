/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.FollowRestrict

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

lemma follows_order_bounded (hn : regular n) (hc : Legal b C) (hd : Legal b D)
    (hle : C ≤ D) (k : ℕ) (hk : l.length + m.length < k)
    (hxy : x ≤ y) (hx : follows n C w x l) (hy : follows n D w y m) :
    x + l.sum ≤ y + m.sum := by
  induction k generalizing w x y l m with
  | zero => omega
  | succ k ih =>
    cases l with
    | nil =>
      cases m with
      | nil => simpa using hxy
      | cons e m =>
        obtain ⟨v,hv,hr,_,rfl,ht⟩ := hy
        have hq : ∀ i ∈ w, ring n x i → i < v := fun i hi hg => (hx i hi hg).elim
        rw [List.sum_cons,←add_assoc]
        exact ih (by simp only [List.length_cons] at hk; omega)
          (left_shift hd hr hxy hv hq) (before_step hx hq) ht
    | cons c l =>
      have hshape := hx
      obtain ⟨u,hu,hr,hm,rfl,ht⟩ := hx
      rw [List.sum_cons,←add_assoc]
      cases m with
      | nil =>
        have hq : ∀ i ∈ w, ring n y i → i < u := fun i hi hg => (hy i hi hg).elim
        exact ih (by simp only [List.length_cons] at hk; omega)
          (right_shift hc hr hxy hu hq) ht (before_step hy hq)
      | cons e m =>
        have hshape' := hy
        obtain ⟨v,hv,hf,hl,rfl,he⟩ := hy
        simp only [List.length_cons] at hk
        rcases lt_trichotomy u v with hu' | rfl | hv'
        · have hq : ∀ i ∈ w, ring n x i → i < v := fun i hi hg => (hm i hi hg).trans_lt hu'
          have hi := ih (by simp only [List.length_cons]; omega)
            (left_shift hd hf hxy hv hq) (before_step hshape hq) he
          simpa only [List.sum_cons,add_assoc] using hi
        · obtain rfl := ring_distinct hn hr hf
          rw [List.sum_cons,←add_assoc]
          exact ih (by omega) (add_le_add_right (hle _) _) ht he
        · have hq : ∀ i ∈ w, ring n y i → i < u := fun i hi hg => (hl i hi hg).trans_lt hv'
          exact ih (by simp only [List.length_cons]; omega)
            (right_shift hc hr hxy hu hq) ht (before_step hshape' hq)

end TetrominoDeposition.Cell
