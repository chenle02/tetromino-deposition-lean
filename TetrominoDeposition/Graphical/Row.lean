/-
Local algebra of a single marked piece. A zero cost reader makes clipping
the negative candidates at the floor harmless. The new top always comes
from a newly deposited cell, including in a column with holes.
-/
module

public import TetrominoDeposition.Graphical.Catalogue

@[expose] public section
noncomputable section

open MeasureTheory Function Set

namespace TetrominoDeposition.Graphical

variable {g : Mark} {j c : ℤ}

lemma read_le (g : Mark) (h : Profile ℕ) (hc : c ∈ readers g) :
    h c - cost g c ≤ landing g h :=
  Finset.le_sup (f := fun i => h i - cost g i) hc

lemma signed_max (g : Mark) (h : Profile ℕ) :
    ∃ c ∈ readers g, (landing g h : ℤ) = (h c : ℤ) - cost g c := by
  obtain ⟨d, hd, he⟩ := floor_reader g
  obtain ⟨c, hc, hm⟩ := (readers g).exists_mem_eq_sup ⟨d, hd⟩ fun i => h i - cost g i
  change landing g h = h c - cost g c at hm
  rcases eq_or_ne (landing g h) 0 with hz | hz
  · have hl := read_le g h hd
    exact ⟨d, hd, by omega⟩
  · exact ⟨c, hc, by omega⟩

lemma raise_max (g : Mark) (j : ℤ) (h : Profile ℕ) :
    (∃ c ∈ readers g, (raise g j h : ℤ) = (h c : ℤ) + weight g j c) ∧
    ∀ c ∈ readers g, (h c : ℤ) + weight g j c ≤ (raise g j h : ℤ) := by
  constructor
  · obtain ⟨c, hc, he⟩ := signed_max g h
    exact ⟨c, hc, by unfold raise weight; omega⟩
  · intro c hc
    have hl := read_le g h hc
    unfold raise weight
    omega

lemma raises_top (hj : j ∈ footprint g) (h : Profile ℕ) : h j < raise g j h := by
  have hh := marked_offsets g j hj
  have hl := read_le g h hh.2.1
  have := hh.2.2.1
  unfold raise
  omega

lemma deposit_top (hj : j ∈ footprint g) (v : Profile Column) :
    top (deposit g j v) = raise g j (top ∘ v) := by
  let h := top ∘ v
  have old : top (v j) < raise g j h := raises_top hj h
  obtain ⟨c, hc, he⟩ := (rows g j).exists_mem_eq_sup (marked_offsets g j hj).1 id
  change (rows g j).sup id = c at he
  have heq : raise g j h = landing g h + c + 1 := by unfold raise; omega
  refine le_antisymm (Finset.sup_le ?_) ?_
  · intro r hr
    rcases Finset.mem_union.mp hr with hv | hi
    · exact (Finset.le_sup (f := fun i => i+1) hv).trans old.le
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
      have hl : k ≤ c := (Finset.le_sup (f := id) hk).trans_eq he
      change landing g h + k + 1 ≤ raise g j h
      omega
  · change raise g j h ≤ _
    rw [heq]
    exact Finset.le_sup (f := fun i => i+1) (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨c, hc, rfl⟩))

lemma landing_eq {h h' : Profile ℕ} (hh : ∀ c ∈ readers g, h c = h' c) :
    landing g h = landing g h' :=
  Finset.sup_congr rfl fun c hc => congrArg (· - cost g c) (hh c hc)

lemma raise_eq {h h' : Profile ℕ} (j : ℤ) (hh : ∀ c ∈ readers g, h c = h' c) :
    raise g j h = raise g j h' := by rw [raise, raise, landing_eq hh]

lemma deposit_eq {v v' : Profile Column} (hj : j ∈ footprint g)
    (hv : ∀ c ∈ readers g, v c = v' c) : deposit g j v = deposit g j v' := by
  have ht : landing g (top ∘ v) = landing g (top ∘ v') :=
    landing_eq fun c hc => congrArg top (hv c hc)
  rw [deposit, deposit, hv j (marked_offsets g j hj).2.1, ht]

end TetrominoDeposition.Graphical
