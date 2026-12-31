/-
Le Chen. Insertion of a rewarded stay preserves every occupied site. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertCompare
public import TetrominoDeposition.Shells.Selected.TraceQuiet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

def stayAt (t : ℝ) (z : Tag) : Decision := ⟨after t,some z,0⟩

def slip (d : Decision) : List Decision → List Decision
  | [] => [d]
  | e :: l => if d.post < e.post then d :: e :: l else e :: slip d l

def walkAt (l : List Decision) (x : ℤ) (c : Layer) : ℤ :=
  Cell.tracedSites (l.map Decision.move) x (l.takeWhile (fun d => decide (d.post ≤ c))).length

lemma walkAt_cons (e : Decision) (l : List Decision) (x : ℤ) (c : Layer) :
    walkAt (e :: l) x c = if e.post ≤ c then walkAt l (x+e.move) c else x := by
  by_cases h : e.post ≤ c <;> simp [walkAt,List.takeWhile,h,Cell.tracedSites]

lemma mem_slip (d e : Decision) (l : List Decision) : e ∈ slip d l ↔ e = d ∨ e ∈ l := by
  induction l with
  | nil => simp [slip]
  | cons f l ih =>
    rw [slip]
    split <;> simp [ih,or_left_comm]

lemma ordered_slip {d : Decision} {l : List Decision}
    (hp : l.Pairwise (fun x y => x.post < y.post))
    (h : ∀ e ∈ l, d.post ≠ e.post) :
    (slip d l).Pairwise (fun x y => x.post < y.post) := by
  induction l with
  | nil => simp [slip]
  | cons e l ih =>
    obtain ⟨hl,ht⟩ := List.pairwise_cons.mp hp
    rw [slip]
    split
    next he =>
      refine List.pairwise_cons.mpr ⟨?_,hp⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl|hf
      · exact he
      · exact he.trans (hl _ hf)
    next he =>
      refine List.pairwise_cons.mpr ⟨?_,ih ht (fun f hf => h f (List.mem_cons_of_mem _ hf))⟩
      intro f hf
      rcases (mem_slip _ _ _).mp hf with rfl|hf
      · exact lt_of_le_of_ne (le_of_not_gt he) (h e List.mem_cons_self).symm
      · exact hl _ hf

lemma walkAt_slip (l : List Decision) (x : ℤ) (c : Layer) (d : Decision) (hd : d.move = 0) :
    walkAt (slip d l) x c = walkAt l x c := by
  induction l generalizing x with
  | nil => rw [slip,walkAt_cons,hd,add_zero]; split <;> rfl
  | cons e l ih =>
    rw [slip]
    split
    next h =>
      rw [walkAt_cons,hd,add_zero]
      split
      · rfl
      next hn =>
        rw [walkAt_cons,ite_eq_right (fun he => hn (h.le.trans he))]
    next => rw [walkAt_cons,walkAt_cons,ih]

lemma slip_reward (l : List Decision) (d : Decision) :
    ((slip d l).map Decision.reward).sum = (l.map Decision.reward).sum + d.reward := by
  induction l with
  | nil => simp [slip]
  | cons e l ih =>
    rw [slip]
    split <;> simp only [List.map_cons,List.sum_cons,ih] <;> omega

end TetrominoDeposition.Shells.Interior
