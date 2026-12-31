/-
Le Chen. Fill a bounded window with stays, preserving the visited site. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

variable {n : Counts} {m : Cell.Bits} {x y q : ℤ} {V : Set ℤ} {w : Set Time}
  {a b u : Time}

/-- A launch at the upper end is the last covering launch. -/
lemma last_at (m : Cell.Bits) (hu : u ∈ w) (hb : ∀ z ∈ w, z ≤ u) (hr : ring n x u) :
    Last n (Cell.marks m) x w u x (Cell.cell (m (x,leftLim (n x) u))) :=
  ⟨hu,⟨hr,rfl⟩,by simp [(Cell.cell_data _).1],fun z hz _ => hb z hz⟩

lemma stay_step {e : Bool} (hn : regular n)
    (hl : Last n (Cell.marks m) x w u x (Cell.cell e))
    (h : traceLine n m a (Ioo a u) x y q V) :
    traceLine n m a w x y (q+1) V := by
  have hc : (0:ℤ) ∈ readers (Cell.cell e) := by
    rw [(Cell.cell_data _).2.1]
    split <;> simp
  refine (route_hit hn hl).mpr ⟨0,hc,V,?_,(insert_eq_of_mem h.mem).symm⟩
  simpa only [(Cell.cell_data e).2.2 0 hc,ite_true,add_zero,add_sub_cancel_right] using h

private lemma stays_aux (hn : regular n) (m : Cell.Bits) (a b : Time) (x : ℤ)
    (j : ℕ) (hw : w ⊆ Ioc a b) (hc : ∀ z ∈ w, n x z ≤ j) :
    ∃ p, 0 ≤ p ∧ traceLine n m a w x x p {x} := by
  induction j using Nat.strong_induction_on generalizing w with
  | _ j ih =>
    rcases last_or_none hn (Cell.marks m) x (fun z hz => (hw hz).2) with no | ⟨u,i,g,hl⟩
    · exact ⟨0,le_rfl,[],.stop no,by simp [visits,seen]⟩
    have hr := Cell.cover_iff.mp hl.covers
    have ht : leftLim (n x) u < j := hr.2.trans_le (hc _ hl.mem)
    have prior : Ioo a u ⊆ Ioc a b := fun _ hz => ⟨hz.1,hz.2.le.trans (hw hl.mem).2⟩
    obtain ⟨p,hp,H⟩ := ih _ ht prior fun _ hz => (hn x).2.1.le_leftLim hz.2
    have last : Last n (Cell.marks m) x w u x (Cell.cell (m (x,leftLim (n x) u))) :=
      ⟨hl.mem,⟨hr,rfl⟩,by simp [(Cell.cell_data _).1],hl.maximal⟩
    exact ⟨p+1,by omega,stay_step hn last H⟩

lemma stays (hn : regular n) (m : Cell.Bits) (x : ℤ) (hw : w ⊆ Ioc a b) :
    ∃ p, 0 ≤ p ∧ traceLine n m a w x x p {x} :=
  stays_aux hn m a b x (n x b) hw (fun _ hz => (hn x).2.1 (hw hz).2)

end TetrominoDeposition.Ring.Box
