/-
Le Chen. The last ring launch and the earlier window of a line route. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Lift.LineRecord
public import TetrominoDeposition.Ring.Lift.Last

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Lift

open Graphical

variable {M : ℕ} [NeZero M] {m n : Counts} {r b : Cell.Bits} {T u s : Time} {x : ℤ}

def rep (M : ℕ) (x : ℤ) : ℤ := (x : ZMod M).val

/-- The site clock and its entire local mark row coincide. -/
def SameSite (M : ℕ) (m : Counts) (r : Cell.Bits) (n : Counts) (b : Cell.Bits) (x : ℤ) :=
  m (rep M x) = n x ∧ ∀ j, r (rep M x,j) = b (x,j)

omit [NeZero M] in
lemma SameSite.jump (he : SameSite M m r n b x) (t : Time) :
    ring m (rep M x) t ↔ ring n x t := by rw [ring,ring,he.1]

lemma Cut.early (h : Cut M m T u s) (hm : regular m) {i : ZMod M} {t : Time}
    (hr : ring m i.val t) (ht : t < u) : t ≤ s := by
  by_contra! hs
  have a := (hm i.val).2.1
  exact hr.2.not_ge (((a.le_leftLim ht).trans_eq (h.before i).symm).trans (a.le_leftLim hs))

lemma Cut.latest (h : Cut M m T u s) (hm : regular m) {i : ZMod M} {t : Time}
    (hr : ring m i.val t) (ht : t ≤ T) : t ≤ u := by
  by_contra! hu
  have a := (hm i.val).2.1
  exact hr.2.not_ge (((a ht).trans_eq (h.after i).symm).trans (a.le_leftLim hu))

lemma Cut.open_window (h : Cut M m T u s) (hm : regular m) (he : SameSite M m r n b x)
    (q : ℤ) (V : Set ℤ) :
    lineRecord n b (Ioo 0 u) x q V ↔ lineRecord n b (Ioc 0 s) x q V := by
  apply line_window
  intro t ht
  have hf := (he.jump t).mpr ht
  exact and_congr_right fun _ => ⟨h.early (i:=(x:ZMod M)) hm hf,fun a => a.trans_lt h.lt⟩

lemma Cut.skip_window (h : Cut M m T u s) (hm : regular m) (he : SameSite M m r n b x)
    {i : ZMod M} (hi : ring m i.val u) (hx : i ≠ (x : ZMod M)) (q : ℤ) (V : Set ℤ) :
    lineRecord n b (Ioc 0 T) x q V ↔ lineRecord n b (Ioc 0 s) x q V := by
  apply line_window
  intro t ht
  have hf := (he.jump t).mpr ht
  refine and_congr_right fun _ => ⟨fun htT => ?_,fun a => (a.trans h.lt.le).trans h.le⟩
  rcases (h.latest (i:=(x:ZMod M)) hm hf htT).eq_or_lt with eq|lt
  · subst t
    have hne : rep M x ≠ (i.val:ℤ) := fun a =>
      hx (ZMod.val_injective M (Int.ofNat_inj.mp a.symm))
    exact (hf.2.ne (((hm i.val).2.2.2.2 u hi).2 _ hne).symm).elim
  · exact h.early (i:=(x:ZMod M)) hm hf lt

lemma Cut.last_line (h : Cut M m T u s) (hm : regular m) (he : SameSite M m r n b x)
    {i : ZMod M} (hi : ring m i.val u) (hx : i = (x : ZMod M)) :
    Last n (Cell.marks b) x (Ioc 0 T) u x (Cell.cell (r (i.val,leftLim (m i.val) u))) := by
  subst i
  have hu := (he.jump u).mp hi
  refine ⟨⟨hu.1,h.le⟩,⟨hu,?_⟩,by simp [(Cell.cell_data _).1],?_⟩
  · change Cell.cell (b (x,leftLim (n x) u)) =
      Cell.cell (r (rep M x,leftLim (m (rep M x)) u))
    rw [he.1,he.2]
  · exact fun t ht hc => h.latest (i:=(x:ZMod M)) hm ((he.jump t).mpr (Cell.cover_iff.mp hc)) ht.2

end TetrominoDeposition.Ring.Lift
