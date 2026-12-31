/-
Le Chen. Only finitely many possible next actions in a bounded interval. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.LineInput.Axis

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.LineInput

open Graphical

open CuttingPlanarity
variable {n m : Counts} {k l : Cell.Bits} {X : Cell.AxisZ} {o : ZeroOption} {i : ℤ}
  {a b : Layer} {d : Decision}

/-- A finite overestimate. No test that this is the first launch is needed. -/
def candidates (X : Cell.AxisZ) (o : ZeroOption) (a b : Layer) (i : ℤ) : Set Decision :=
  {d | d.Allowed ∧ d.post ≤ b ∧ ∃ x, a ≤ x ∧ Required X o i x d.post d.tag}

lemma move_bound (h : d.Allowed) : d.move ∈ Icc (-1 : ℤ) 1 := by
  unfold Decision.Allowed at h
  rw [mem_Icc]
  cases ht : d.tag with
  | none => rw [ht] at h; change d.move = -1 at h; omega
  | some z =>
    rw [ht] at h
    change d.move ∈ readers (Cell.cell z.2) at h
    rw [(Cell.cell_data _).2.1] at h
    split at h <;> simp at h <;> omega

lemma offset (h : d.Allowed) : d.move ∈ ({-1,0,1} : Finset ℤ) := by
  have := mem_Icc.mp (move_bound h)
  simp only [Finset.mem_insert,Finset.mem_singleton]
  omega

lemma finite_candidates (hX : RegularAxis X) (o : ZeroOption) (a b : Layer) (i : ℤ) :
    (candidates X o a b i).Finite := by
  have posts := (((finite_times hX a b i).image after).insert between).insert (after 0)
  have tags := ((finite_univ (α := Bool)).image fun e => some (i,e)).insert none
  have all := (posts.prod (tags.prod (finite_Icc (-1 : ℤ) 1))).image
    fun v => Decision.mk v.1 v.2.1 v.2.2
  apply all.subset
  rintro d ⟨hd,hb,x,hx,hr⟩
  refine ⟨(d.post,d.tag,d.move),⟨?_,?_,move_bound hd⟩,rfl⟩
  · rcases hr with ⟨t,e,hl,rfl,hy,_⟩ | ⟨_,_,_,hy,_⟩ | ⟨_,_,_,hy,_⟩
    · exact .inr (.inr ⟨t,⟨hx,hy.symm.trans_le hb,e,hl⟩,hy.symm⟩)
    · exact .inr (.inl hy)
    · exact .inl hy
  · rcases hr with ⟨_,e,_,_,_,hz⟩ | ⟨_,_,_,_,hz⟩ | ⟨_,_,_,_,hz⟩
    · exact .inr ⟨e,mem_univ _,hz.symm⟩
    · exact .inr ⟨true,mem_univ _,hz.symm⟩
    · exact .inl hz

end TetrominoDeposition.Shells.LineInput
