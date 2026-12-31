/-
Le Chen. Every successful request selects a subsequence of the actual word. Book L:rc-early,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Orders

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

open Graphical Lift Shortfall Returns

variable {L : ℕ} [NeZero L] {n : Counts} {m : Cell.Bits} {s t : Time}

private lemma in_slice (hn : regular n) (i : ZMod L) (e : Bool)
    (h : Cell.fieldOf n m (i.val,e) s < Cell.fieldOf n m (i.val,e) t) :
    (i,Cell.cell e) ∈ sliceWord L n m s t := by
  obtain ⟨u,hu,hr,he⟩ := stream_launch hn h
  have lo := total_le_prior (L := L) hn hu.1
  have hi := total_mono L hn hu.2
  rw [total_jump (i:=i) hn hr] at hi
  apply List.mem_iff_getElem.mpr
  refine ⟨prior (sites L n) u - total (sites L n) s,?_,?_⟩
  · simp only [sliceWord,word,List.length_drop,List.length_map,List.length_range]
    omega
  · simp only [sliceWord,word,List.getElem_drop,List.getElem_map,List.getElem_range,
      Nat.add_sub_of_le lo,letter,colour_at (i:=i) hn hr]
    exact congrArg (fun g => (i,g)) he

lemma orders_sublist (hn : regular n) {w : List (Letter L)}
    (h : orders (Cell.fieldOf n m) s w t) : w.reverse.Sublist (sliceWord L n m s t) := by
  induction w generalizing t with
  | nil => simp
  | cons a w ih =>
    rw [orders] at h
    obtain ⟨e,r,he,hs,ht,hg,tail⟩ := h
    rw [List.reverse_cons,slice_append L hn m hs ht.le]
    apply (ih tail).append
    rw [List.singleton_sublist]
    have hm := in_slice hn a.1 e hg
    rwa [← he,Prod.mk.eta] at hm

omit [NeZero L] in
/-- The extra launches can be used for stays. The estimate holds for
any incoming profile, including the one produced by a common prefix. -/
lemma sublist_le {w v : List (Letter L)} (hw : Fits w) (hs : v.Sublist w) (h : Surface L) :
    run v h ≤ run w h := by
  induction hs generalizing h with
  | slnil => exact le_rfl
  | @cons v w a _ ih =>
    have hf : Fits w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have hg := launch_grows (hw a (by simp)) h
    refine (ih hf h).trans ?_
    intro x
    exact (run_compare hf h (launch h a) 0
      (fun y => by simpa only [add_zero] using hg y) x).trans_eq (add_zero _)
  | cons_cons a _ ih =>
    exact ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) (launch h a)

end TetrominoDeposition.Ring.Early
