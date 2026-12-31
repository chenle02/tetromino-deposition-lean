/-
Le Chen. Extend a layered subpath to the enclosing interval by stays. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Layers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

variable {n : Counts} {m : Cell.Bits} {x y q : ℤ} {V : Set ℤ} {w : Set Time}
  {p a b t : Time}

/-- Keep the exact endpoint sites and the entire visited set. If the
lower time is taken, the enclosing interval must start strictly earlier. -/
lemma extend_segment (hn : regular n) (hp : p ≤ a) (hab : a ≤ b) (ht : b ≤ t)
    (hi : Ioo a b ⊆ w) (ho : w ⊆ Icc a b) (hs : a ∈ w → p < a)
    (h : segment n m a w x y q V) :
    ∃ r, q ≤ r ∧ traceLine n m p (Ioc p t) x y r V := by
  obtain ⟨z,r,l,U,W,top,bot,rfl,rfl⟩ := h
  obtain ⟨r',hr,top'⟩ := close_top hn hi ho top
  obtain ⟨l',hl,bot'⟩ := close_bottom hn hp hs bot
  have mid := trace_join hp (show Ioc a b ⊆ Ioi a from fun _ hz => hz.1) top' bot'
  rw [Ioc_union_Ioc_eq_Ioc hp hab] at mid
  obtain ⟨d,hd,stay⟩ := stays hn m x (Subset.refl (Ioc b t))
  have full := trace_join (hp.trans hab) (show Ioc b t ⊆ Ioi b from fun _ hz => hz.1) stay mid
  rw [Ioc_union_Ioc_eq_Ioc (hp.trans hab) ht,singleton_union,insert_eq_of_mem mid.mem] at full
  exact ⟨l'+r'+d,by omega,full⟩

end TetrominoDeposition.Ring.Box
