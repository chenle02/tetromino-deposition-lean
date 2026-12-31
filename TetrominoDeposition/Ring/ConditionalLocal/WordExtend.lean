/-
Le Chen. Extending an exact lifted return by stays inside a chronological word. Book, Chapter
17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLocal.Target
public import TetrominoDeposition.Ring.Cut
public import TetrominoDeposition.Ring.Last
import Mathlib.Tactic.Tauto

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined

variable {L : ℕ}

lemma prefix_word (L : ℕ) [NeZero L] {n : Counts} (hn : regular n) (m : Cell.Bits)
    (a b : Time) (h : a ≤ b) : word L n m a <+: word L n m b := by
  rw [List.prefix_iff_eq_take]
  simp only [word,List.length_map,List.length_range,← List.map_take,List.take_range,
    Nat.min_eq_left (total_mono L hn h)]

lemma prefix_double {w : Time → List (Letter L)} (hp : ∀ a b, a ≤ b → w a <+: w b)
    (a b : Time) (h : a ≤ b) : doubled (w a) <+: doubled (w b) := by
  obtain ⟨u,hu⟩ := hp a b h
  exact ⟨doubled u,by simp only [← hu,doubled,List.flatMap_append]⟩

lemma drop_double {u w : List (Letter L)} (hp : u <+: w) :
    (doubled w).drop (doubled u).length = doubled (w.drop u.length) := by
  obtain ⟨l,rfl⟩ := hp
  simp only [doubled,List.flatMap_append,List.drop_append_length]

/-- The inner ordinary window is a contiguous part of the larger slice.
Neither cut index has to agree with a whole launch count. -/
lemma inner_slice {u v w : List (Letter L)} {i j : ℕ}
    (hu : u <+: v) (hv : v <+: w) (hi : i ≤ u.length) (hj : v.length ≤ j) :
    ∃ l r : List (Letter L), (w.take j).drop i = l ++ v.drop u.length ++ r := by
  have ht : v <+: w.take j := by
    rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left hj]
    exact List.prefix_iff_eq_take.mp hv
  obtain ⟨r,hr⟩ := ht
  have he := congrArg (List.drop i) (List.prefix_iff_eq_append.mp hu)
  rw [List.drop_append_of_le_length hi] at he
  exact ⟨u.drop i,r,by rw [← hr,List.drop_append_of_le_length (hi.trans hu.length_le),he]⟩

lemma word_stays (w : List (Letter L)) (x : ℤ) :
    ∃ q, 0 ≤ q ∧ traceRing w x x q {x} := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨0,le_rfl,trace_nil.mpr ⟨rfl,rfl,rfl⟩⟩
  | append_singleton w a ih =>
    obtain ⟨q,hq,ht⟩ := ih
    obtain ⟨r,hr,hr₀⟩ := stay_edge a x
    refine ⟨q+r,add_nonneg hq hr₀,(trace_append a).mpr ?_⟩
    exact ⟨x,r,{x},hr,by rwa [add_sub_cancel_right],(insert_eq_of_mem ht.mem).symm⟩

private lemma join_same_lift {u w : List (Letter L)} {x q r : ℤ} {U V : Set ℤ}
    (he : traceRing u x x q U) (hl : traceRing w x x r V) :
    traceRing (u ++ w) x x (q+r) (U ∪ V) := by
  obtain ⟨es,he,rfl⟩ := he
  obtain ⟨ls,hl,rfl⟩ := hl
  refine ⟨ls ++ es,?_,?_⟩
  · rw [List.reverse_append,walk_append_iff]
    exact ⟨x,ls,es,q,r,hl,he,rfl,rfl⟩
  · ext z
    simp only [seen,mem_union,mem_ofPred_eq,List.mem_cons,List.mem_append]
    tauto

lemma pad_return {w : List (Letter L)} {x q : ℤ} {V : Set ℤ}
    (h : traceRing w x x q V) (l r : List (Letter L)) :
    ∃ p, q ≤ p ∧ traceRing (l ++ w ++ r) x x p V := by
  obtain ⟨a,ha,hl⟩ := word_stays l x
  obtain ⟨b,hb,hr⟩ := word_stays r x
  have hp := join_same_lift (join_same_lift hl h) hr
  rw [singleton_union,insert_eq_of_mem h.mem,
    union_eq_self_of_subset_right (singleton_subset_iff.mpr h.mem)] at hp
  exact ⟨a+q+b,by omega,hp⟩

end TetrominoDeposition.Ring.Returns
