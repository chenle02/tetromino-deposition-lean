/-
Le Chen. An ordinary launch has one clock tag and moves at most one step. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.CuttingPlanarity.Adjacent
public import TetrominoDeposition.Cell.ColourJumps
public import TetrominoDeposition.Cell.Rule

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.CuttingPlanarity

open Graphical

variable {X : Cell.AxisZ} {o : ZeroOption} {p q : History} {a b c : Layer}
variable {t : ℝ} {i j : ℤ} {e f : Bool}

lemma one_tag {n : Counts} {b : Cell.Bits} {r : Time}
    (hn : regular n) (he : ring (Cell.stream e n b) i r) (hf : ring (Cell.stream f n b) j r) :
    i = j ∧ e = f := by
  obtain ⟨hi,hie⟩ := (Cell.stream_ring hn b e).mp he
  obtain ⟨hj,hjf⟩ := (Cell.stream_ring hn b f).mp hf
  have eq : j = i := by
    by_contra h
    exact hj.2.ne (((hn i).2.2.2.2 _ hi).2 j h).symm
  subst j
  exact ⟨rfl,hie.symm.trans hjf⟩

lemma launch_unique (hX : RegularAxis X) (he : Launch X t (i,e))
    (hf : Launch X t (j,f)) : i = j ∧ e = f := by
  obtain ⟨n,m,b,c,hn,hm,rfl⟩ := hX
  by_cases ht : 0 < t
  · simp only [Launch,ite_eq_left ht,Cell.storeField,Cell.fieldOf,Int.toNat_natCast] at he hf
    exact one_tag (b := b) hn he hf
  · simp only [Launch,ite_eq_right ht,Cell.storeField,Cell.fieldOf,Int.toNat_natCast] at he hf
    exact one_tag (b := c) hm he hf

lemma ordinary_step {d : Decision} (hp : p.Valid X none) (hd : d ∈ p.steps) :
    ∃ t e, p.first ≤ before t ∧ d.post = after t ∧
      d.tag = some (p.site (before t),e) ∧ Launch X t (p.site (before t),e) ∧
      -1 ≤ d.move ∧ d.move ≤ 1 := by
  obtain ⟨ha,_,x,hx,hreq⟩ := hp.2.2.2.2.1 d hd
  simp only [Required, reduceCtorEq, false_and, exists_false, or_false] at hreq
  obtain ⟨s,k,hl,rfl,hb,hz⟩ := hreq
  refine ⟨s,k,hx,hb,hz,hl,?_⟩
  rw [Decision.Allowed,hz] at ha
  change d.move ∈ readers (Cell.cell k) at ha
  rw [(Cell.cell_data _).2.1] at ha
  split at ha <;> simp at ha <;> omega

end TetrominoDeposition.Shells.CuttingPlanarity
