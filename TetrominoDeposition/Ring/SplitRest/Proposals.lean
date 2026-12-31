/-
Le Chen. The same merged record, read before and after splitting the exterior. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.SplitRest.Singles

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.SplitRest

open Graphical Confined Lift Crossing Exterior TwoChances ExteriorModel
open scoped Classical

variable {L : ℕ} [NeZero L] {n : Counts}

/-- The letters actually emitted by one proposal. -/
def pick (S : Set (ZMod (2*L))) (e : Bool) (a : Letter (2*L)) :=
  emit S ((a.1, e), a.2)

/-- On a single merged record leave each arc letter single. Off the
arcs, use either a pair from the lower site or all the single letters. -/
def output (L : ℕ) [NeZero L] (e : Bool) (a : Letter (2*L)) :=
  if a.1 ∈ arcs L then [a] else pick (arcs L)ᶜ e a

lemma read_true (w : List (Letter (2*L))) : w.flatMap (output L true) = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons, ih]
    by_cases h : a.1 ∈ arcs L <;> simp [output, pick, emit, h]

/-- Prefix of the proposed word, before adding the fixed groups. -/
def offered (S : Set (ZMod (2*L))) (e : Bool) (n : Counts) (k : Cell.Bits) (r : Time) :=
  (word (2*L) n k r).flatMap (pick S e)

lemma prefix_mono (S : Set (ZMod (2*L))) (e : Bool) (hn : regular n) (k : Cell.Bits)
    {s t : Time} (h : s ≤ t) :
    (offered S e n k s).length ≤ (offered S e n k t).length :=
  (prefix_flatMap (pick S e) (word_prefix hn k h)).length_le

lemma insert_eq {S : Set (ZMod (2*L))} {D : List (Background (2*L))} {r : Time}
    (hd : fixedOutside S r D) (e : Bool) (hn : regular n) (k : Cell.Bits) :
    pairedWord S r D n (bitsOf e) (rowsFor (2*L) e k) =
      asm (offered S e n k) fixedGroup r D 0 := by
  have he : upto D r = D :=
    List.filter_eq_self.mpr fun d h => decide_eq_true (hd.2.2 d h).1
  have hz : choices n (bitsOf e) (rowsFor (2*L) e k) = slots L e n k :=
    funext fun j => fixed_choices e n k j
  have hp : props L (emit S) n (slots L e n k) = offered S e n k := by
    funext t; simp [props, offered, word, List.flatMap_map, slots, pick]
  have h := fillE_asm (emit S) id hn (slots L e n k) hd.2.1 r
  rw [he, hp] at h
  rw [pairedWord, fill_eq, hz]
  exact h

variable {n₁ n₂ : Counts} {k₁ k₂ : Cell.Bits}

lemma arcs_merge (hm : regular (mergeCounts L n₁ n₂)) (h₂ : regular n₂) :
    offered (arcs L) true (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) =
      offered (arcs L) true n₂ k₂ := by
  have he : ∀ a : Letter (2*L), ((a.1.val : ℕ) : ℤ) ∉ (exterior L)ᶜ →
      pick (arcs L) true a = [] := by
    intro a ha
    have : a.1 ∉ arcs L := ha
    simp [pick, emit, this]
  funext r
  rw [offered, offered, rst_word _ hm _ he, rst_word _ h₂ _ he, rst_merge_int, rstB_merge_int]

lemma outside_merge (hm : regular (mergeCounts L n₁ n₂)) (h₁ : regular n₁) (e : Bool) :
    offered (arcs L)ᶜ e (mergeCounts L n₁ n₂) (mergeBits L k₁ k₂) =
      offered (arcs L)ᶜ e n₁ k₁ := by
  have he : ∀ a : Letter (2*L), ((a.1.val : ℕ) : ℤ) ∉ exterior L →
      pick (arcs L)ᶜ e a = [] := by
    intro a ha
    have : a.1 ∈ arcs L := ha
    simp [pick, emit, this]
  have hn : rst (exterior L) (mergeCounts L n₁ n₂) = rst (exterior L) n₁ := by
    funext i
    by_cases hi : i ∈ exterior L <;> simp [rst, mergeCounts, hi]
  have hk : rstB (exterior L) (mergeBits L k₁ k₂) = rstB (exterior L) k₁ := by
    funext i
    by_cases hi : i.1 ∈ exterior L <;> simp [rstB, mergeBits, hi]
  funext r
  rw [offered, offered, rst_word _ hm _ he, rst_word _ h₁ _ he, hn, hk]

end TetrominoDeposition.Ring.SplitRest
