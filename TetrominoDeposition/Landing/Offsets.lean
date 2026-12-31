/-
Elementary lemmas on the fixed catalogue, the costs and finite columns.
No hypothesis about how a column was obtained is used.
-/
module

public import TetrominoDeposition.Graphical.Row
public import Mathlib.Data.ZMod.Basic

@[expose] public section
noncomputable section

open Function Set TetrominoDeposition.Graphical

namespace TetrominoDeposition.Landing

variable {g : Mark} {j c : ℤ} {r d : ℕ}

lemma row_iff : r ∈ rows g j ↔ (j,r) ∈ piece g.1 := by
  constructor
  · intro hr
    obtain ⟨⟨x,y⟩, hxy, he⟩ := Finset.mem_image.mp hr
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hxy
    change x = j at hx
    change y = r at he
    rwa [← hx, ← he]
  · exact fun hm => Finset.mem_image.mpr ⟨(j,r), Finset.mem_filter.mpr ⟨hm,rfl⟩,rfl⟩

lemma in_foot (g : Mark) (h : (j,r) ∈ piece g.1) : j ∈ footprint g :=
  Finset.mem_image.mpr ⟨_, h, rfl⟩

lemma cell_range (g : Mark) (h : (j,r) ∈ piece g.1) : 0 ≤ j ∧ j ≤ 3 :=
  Finset.mem_Icc.mp (footprint_range g j (in_foot g h))

lemma zero_row : ∀ p : Shape, ((piece p).filter fun z => z.2 = 0).Nonempty := by
  decide

lemma exists_floor_offset (p : Shape) : ∃ j : ℤ, (j,0) ∈ piece p := by
  obtain ⟨⟨j,r⟩,h⟩ := zero_row p
  obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
  change r = 0 at he
  exact ⟨j, he ▸ hm⟩

lemma height_bound {v : Column} (hr : r ∈ v) : r + 1 ≤ top v :=
  Finset.le_sup (f := fun q => q + 1) hr

lemma top_cell {v : Column} (hv : 0 < top v) : ∃ r ∈ v, top v = r + 1 := by
  have hn : v.Nonempty := by
    by_contra h
    simp [top, Finset.not_nonempty_iff_eq_empty.mp h] at hv
  exact v.exists_mem_eq_sup hn (fun r => r+1)

lemma cost_bound (hd : d ∈ costs g c) : cost g c ≤ d := by
  have hn : (costs g c).Nonempty := ⟨d, hd⟩
  rw [cost, dite_eq_left hn]
  exact Finset.min'_le _ _ hd

lemma cost_attained (hc : c ∈ readers g) : cost g c ∈ costs g c := by
  have hn := (Finset.mem_filter.mp hc).2
  rw [cost, dite_eq_left hn]
  exact Finset.min'_mem _ _

lemma cost_source (hd : d ∈ costs g c) :
    (c,d) ∈ piece g.1 ∨ (g.2 = true ∧ ∃ j r, (j,r) ∈ piece g.1 ∧
      |j-c| = 1 ∧ (c,r) ∉ piece g.1 ∧ d = r + 1) := by
  rcases Finset.mem_union.mp hd with hr | he
  · exact .inl (row_iff.mp hr)
  right
  by_cases h : g.2 = true
  · rw [ite_eq_left h] at he
    obtain ⟨⟨j,r⟩, hm, hr⟩ := Finset.mem_image.mp he
    obtain ⟨hp, ha, hn⟩ := Finset.mem_filter.mp hm
    exact ⟨h,j,r,hp,ha,hn,hr.symm⟩
  · simp [h] at he

lemma support_cost (g : Mark) (h : (j,r) ∈ piece g.1) : r ∈ costs g j :=
  Finset.mem_union_left _ (row_iff.mpr h)

lemma lateral_cost (he : g.2 = true) (h : (j,r) ∈ piece g.1) (ha : |j-c| = 1)
    (hn : (c,r) ∉ piece g.1) : r + 1 ∈ costs g c := by
  apply Finset.mem_union_right
  rw [ite_eq_left he]
  exact Finset.mem_image.mpr ⟨(j,r), Finset.mem_filter.mpr ⟨h,ha,hn⟩, rfl⟩

lemma cand_le (h : Profile ℕ) (hc : c ∈ Finset.Icc (-1 : ℤ) 4)
    (hd : d ∈ costs g c) : h c ≤ landing g h + d := by
  have hl := read_le g h (Finset.mem_filter.mpr ⟨hc, d, hd⟩)
  have := cost_bound hd
  omega

lemma in_range (g : Mark) (h : (j,r) ∈ piece g.1) (ha : |j-c| ≤ 1) :
    c ∈ Finset.Icc (-1 : ℤ) 4 := by
  obtain ⟨_,_⟩ := cell_range g h
  rw [abs_le] at ha
  exact Finset.mem_Icc.mpr (by omega)

lemma offset_cast_inj {L : ℕ} {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (hiL : i.toNat < L) (hjL : j.toNat < L) (e : (i : ZMod L) = j) : i = j := by
  have e' : (i.toNat : ZMod L) = j.toNat := by
    rwa [← Int.cast_natCast, Int.toNat_of_nonneg hi, ← Int.cast_natCast, Int.toNat_of_nonneg hj]
  have eq := congrArg ZMod.val e'
  rw [ZMod.val_natCast_of_lt hiL, ZMod.val_natCast_of_lt hjL] at eq
  omega

end TetrominoDeposition.Landing
