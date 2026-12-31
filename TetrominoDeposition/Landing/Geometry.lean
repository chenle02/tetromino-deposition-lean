/-
Geometry on the line and the ring. Only footprint columns must be
distinct. There is no injectivity hypothesis on the read neighbourhood.
-/
module

public import TetrominoDeposition.Landing.Target
public import TetrominoDeposition.Landing.Scores

@[expose] public section
noncomputable section

open Function Set TetrominoDeposition.Graphical

namespace TetrominoDeposition.Landing

variable {X : Type} [Ring X] {g : Mark} {a : X} {j : ℤ} {r : ℕ}

def Separate (a : X) (g : Mark) : Prop :=
  InjOn (fun j : ℤ => a + j) (footprint g : Set ℤ)

lemma line_separate (a : ℤ) (g : Mark) : Separate a g := by
  intro i _ j _ e
  exact add_left_cancel e

lemma footprint_width (hj : j ∈ footprint g) : 0 ≤ j ∧ j.toNat < width g := by
  obtain ⟨⟨c,r⟩, hm, rfl⟩ := Finset.mem_image.mp hj
  have h : c.toNat ≤ (piece g.1).sup (fun z => z.1.toNat) :=
    Finset.le_sup (f := fun z => z.1.toNat) hm
  refine ⟨(cell_range g hm).1, ?_⟩
  change c.toNat < 1 + _
  omega

lemma ring_separate {L : ℕ} (a : ZMod L) (hL : width g < L) : Separate a g := by
  intro i hi j hj e
  obtain ⟨hi₀, hiw⟩ := footprint_width (g := g) hi
  obtain ⟨hj₀, hjw⟩ := footprint_width (g := g) hj
  exact offset_cast_inj hi₀ hj₀ (hiw.trans hL) (hjw.trans hL) (add_left_cancel e)

lemma Separate.distinct (sep : Separate a g) (y : ℤ) :
    InjOn (move a y) (piece g.1 : Set (ℤ × ℕ)) := by
  rintro ⟨j,r⟩ hj ⟨k,s⟩ hk e
  obtain ⟨he, hr⟩ := Prod.mk.inj e
  have hjk := sep (in_foot g hj) (in_foot g hk) he
  change y + (r : ℤ) = y + (s : ℤ) at hr
  exact Prod.ext hjk (show r = s by omega)

lemma placed (a : X) (y : ℤ) (hp : (j,r) ∈ piece g.1) :
    (a+j,y+r) ∈ placement g a y := ⟨(j,r), hp, rfl⟩

lemma floor_iff (g : Mark) (a : X) (y : ℕ) : Floor g a y ↔ y = 0 := by
  constructor
  · rintro ⟨_, ⟨⟨j,r⟩, _, rfl⟩, he⟩
    change (y : ℤ) + r - 1 < 0 at he
    omega
  · obtain ⟨j, hj⟩ := exists_floor_offset g.1
    rintro rfl
    exact ⟨_, placed (g := g) a _ hj, by simp⟩

omit [Ring X] in
lemma hit_bound {v : X → Column} {x : X} {z : ℤ} (h : occupied v x z) :
    z < (top (v x) : ℤ) := by
  obtain ⟨r, hr, rfl⟩ := h
  have := height_bound hr
  omega

omit [Ring X] in
lemma hits_top {v : X → Column} {x : X} {z : ℤ} (h : 0 < top (v x))
    (e : z + 1 = (top (v x) : ℤ)) : occupied v x z := by
  obtain ⟨r, hr, he⟩ := top_cell h
  exact ⟨r, hr, by omega⟩

def viewAt (v : X → Column) (a : X) : Profile Column := fun c => v (a+c)

def level (v : X → Column) (g : Mark) (a : X) := landing g (top ∘ viewAt v a)

lemma clearance (v : X → Column) (a : X) (g : Mark) (hp : (j,r) ∈ piece g.1) :
    top (v (a+j)) ≤ level v g a + r :=
  support_le g (top ∘ viewAt v a) hp

lemma valid_above (sep : Separate a g) (v : X → Column) {y : ℤ}
    (h : (level v g a : ℤ) ≤ y) : Valid v g a y := by
  refine ⟨sep.distinct y, ?_⟩
  rintro _ ⟨⟨j,r⟩, hp, rfl⟩
  change 0 ≤ y + r ∧ ¬occupied v (a+j) (y+r)
  have := clearance v a g hp
  exact ⟨by omega, fun hn => by have := hit_bound hn; omega⟩

end TetrominoDeposition.Landing
