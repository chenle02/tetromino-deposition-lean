/-
Le Chen. Contraction of cyclic variation for a common word of single cells. Book, Chapters 8
and 17.
-/
module

public import TetrominoDeposition.Ring.Launch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ}

def cellWord (w : List (Letter L)) := ∀ a ∈ w, ∃ e, a.2 = Cell.cell e

lemma cell_off (a : ZMod L) (e : Bool) (h : Surface L) (i : ZMod L) (hne : i ≠ a) :
    launch h (a,Cell.cell e) i = h i := by
  refine off_foot _ _ _ ?_
  intro j hj
  change j ∈ footprint (Cell.cell e) at hj
  rw [(Cell.cell_data e).1,Finset.mem_singleton] at hj
  subst j
  simpa only [Int.cast_zero,add_zero] using hne.symm

/-- Reading a maximizer for the first surface gives an upper bound by
one of the three discrepancies before the launch. -/
private lemma cell_diff_upper (hL : 3 ≤ L) (a : ZMod L) (e : Bool) (h k : Surface L) :
    let t := (launch h (a,Cell.cell e) - launch k (a,Cell.cell e)) a
    t ≤ (h-k) a ∨ t ≤ (h-k) (a-1) ∨ t ≤ (h-k) (a+1) := by
  cases e <;> simp only [Pi.sub_apply,single_cell hL,Bool.false_eq_true,ite_false,ite_true]
  · exact .inl (by linarith)
  · rcases max_choice (h a + 1) (max (h (a-1)) (h (a+1))) with hc|hn
    · left
      rw [hc]
      linarith only [le_max_left (k a + 1) (max (k (a-1)) (k (a+1)))]
    · right
      rw [hn]
      have hb := le_max_right (k a + 1) (max (k (a-1)) (k (a+1)))
      rcases max_choice (h (a-1)) (h (a+1)) with hl|hr
      · left
        rw [hl]
        exact sub_le_sub le_rfl ((le_max_left _ _).trans hb)
      · right
        rw [hr]
        exact sub_le_sub le_rfl ((le_max_right _ _).trans hb)

/-- Moving the middle value inside the range of a triple cannot increase
the sum of the two absolute differences. -/
private lemma two_edges {x y z t : ℝ}
    (hl : y ≤ t ∨ x ≤ t ∨ z ≤ t) (hu : t ≤ y ∨ t ≤ x ∨ t ≤ z) :
    |t - x| + |z - t| ≤ |y - x| + |z - y| := by
  have p := le_abs_self (y-x)
  have q := le_abs_self (z-y)
  have r := neg_le_abs (y-x)
  have s := neg_le_abs (z-y)
  rcases abs_choice (t-x) with h|h <;> rcases abs_choice (z-t) with k|k <;> rw [h,k]
  · linarith only [p,q]
  · rcases hu with a|a|a <;> linarith only [a,p,q,r,s]
  · rcases hl with a|a|a <;> linarith only [a,p,q,r,s]
  · linarith only [r,s]

variable [NeZero L]

def cyclicVar (h : Surface L) := ∑ i, |h (i+1) - h i|

lemma cyclic_triangle (h k : Surface L) : cyclicVar h ≤ cyclicVar k + cyclicVar (h-k) := by
  unfold cyclicVar
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.sub_apply]
  calc
    _ = |(k (i+1) - k i) + ((h (i+1) - k (i+1)) - (h i - k i))| := by
      congr 1
      ring
    _ ≤ _ := abs_add_le _ _

lemma variation_launch (hL : 3 ≤ L) (a : ZMod L) (e : Bool) (h k : Surface L) :
    cyclicVar (launch h (a,Cell.cell e) - launch k (a,Cell.cell e)) ≤ cyclicVar (h-k) := by
  let _ : Fact (1 < L) := ⟨by omega⟩
  have hl : a-1 ≠ a := fun he => one_ne_zero (sub_eq_self.mp he)
  have hr : a+1 ≠ a := by simp
  let F := launch h (a,Cell.cell e) - launch k (a,Cell.cell e)
  let G := h-k
  have hoff (i : ZMod L) (hi : i ≠ a) : F i = G i := by
    simp only [F,G,Pi.sub_apply,cell_off a e h i hi,cell_off a e k i hi]
  have hb : G a ≤ F a ∨ G (a-1) ≤ F a ∨ G (a+1) ≤ F a := by
    have hu := cell_diff_upper hL a e k h
    simp only [F,G,Pi.sub_apply] at hu ⊢
    rcases hu with p|p|p
    · exact .inl (by linarith only [p])
    · exact .inr (.inl (by linarith only [p]))
    · exact .inr (.inr (by linarith only [p]))
  change cyclicVar F ≤ cyclicVar G
  unfold cyclicVar
  rw [← Finset.sum_add_sum_compl {a-1,a} (fun i => |F (i+1) - F i|),
      ← Finset.sum_add_sum_compl {a-1,a} (fun i => |G (i+1) - G i|)]
  refine add_le_add ?_ (le_of_eq ?_)
  · simp only [Finset.sum_pair hl,sub_add_cancel,hoff _ hl,hoff _ hr]
    exact two_edges hb (cell_diff_upper hL a e h k)
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hn := Finset.mem_compl.mp hi
    have h₀ : i ≠ a := fun he => hn (Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr he)))
    have h₁ : i+1 ≠ a := fun he => hn (Finset.mem_insert.mpr (.inl (eq_sub_iff_add_eq.mpr he)))
    rw [hoff _ h₁,hoff _ h₀]

lemma variation_run (hL : 3 ≤ L) {w : List (Letter L)} (hw : cellWord w)
    (h k : Surface L) : cyclicVar (run w h - run w k) ≤ cyclicVar (h-k) := by
  induction w generalizing h k with
  | nil => exact le_rfl
  | cons b w ih =>
    have ht : cellWord w := fun c hc => hw c (List.mem_cons.mpr (.inr hc))
    obtain ⟨e,he⟩ := hw b (List.mem_cons.mpr (.inl rfl))
    have hb : b = (b.1,Cell.cell e) := Prod.ext rfl he
    refine (ih ht (launch h b) (launch k b)).trans ?_
    rw [hb]
    exact variation_launch hL b.1 e h k

end TetrominoDeposition.Ring
