/-
Le Chen. L:large-words, the two local regions and the exterior test. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.LargeWordsTarget
public import TetrominoDeposition.Ring.Sign.Tick

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Large

open Graphical TetrominoDeposition.Ring

abbrev w (g : Mark) : ℤ := Landing.width g

lemma widths (g : Mark) : 1 ≤ w g ∧ w g ≤ 4 := by
  have h₁ := Sign.width_pos g
  have h₂ : ∀ g : Mark, Landing.width g ≤ 4 := by decide
  specialize h₂ g
  unfold w
  omega

variable {L : ℕ} {g : Mark} {l r : ℤ} {a : ZMod L}

lemma mem_band {j : ℤ} (h : l ≤ j) (k : j ≤ r) : (j : ZMod L) ∈ band L l r :=
  Finset.mem_image.mpr ⟨j,Finset.mem_Icc.mpr ⟨h,k⟩,rfl⟩

lemma sub_band {b c : ℤ} (h : l ≤ b) (k : c ≤ r) (ha : a ∈ band L b c) :
    a ∈ band L l r := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  exact mem_band (h.trans hj₁) (hj₂.trans k)

def Local (g : Mark) (v : List (Letter L)) : Prop :=
  ∀ p ∈ v, p.2 = g ∧ p.1 ∈ band L (-1) (2 * w g)

lemma Local.append {v u : List (Letter L)} (hv : Local g v) (hu : Local g u) :
    Local g (v ++ u) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hv p) (hu p)

lemma Local.repeat {n : ℕ} (ha : a ∈ band L (-1) (2 * w g)) :
    Local g (List.replicate n (a,g)) := by
  intro p hp
  rw [List.eq_of_mem_replicate hp]
  exact ⟨rfl,ha⟩

lemma Local.fits {v : List (Letter L)} (hv : Local g v) (hw : Landing.width g < L) :
    Fits v := fun p hp => by rw [(hv p hp).1]; exact hw

private lemma offset {j : ℤ} (hj : j ∈ readers g ∨ j ∈ footprint g) :
    -1 ≤ j ∧ j ≤ w g :=
  Sign.readers_span g j (hj.elim id fun h => (step_bounds g j h).1)

/-- A common read or write supplies a short representative of the outside anchor. -/
lemma separate {v u : List (Letter L)} (h : Local g (v ++ u)) (g' : Mark) :
    isolatedFrom v u (band L (-6) (3 * w g + 1)) g' := by
  rintro z hz p hp x ⟨j,hj,hx⟩ ⟨k,hk,hy⟩
  obtain ⟨he,ha⟩ := h p hp
  obtain ⟨i,hi,ei⟩ := Finset.mem_image.mp ha
  obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
  rw [he] at hj
  obtain ⟨hj₁,hj₂⟩ := offset hj
  obtain ⟨hk₁,hk₂⟩ := offset (g := g') hk
  have hw := (widths g').2
  change z + k = x at hy
  apply hz
  have e : ((i+j-k : ℤ) : ZMod L) = z := by
    rw [Int.cast_sub, Int.cast_add, ei, hx, ← hy, add_sub_cancel_right]
  exact e ▸ mem_band (by omega : -6 ≤ i+j-k) (by omega : i+j-k ≤ 3 * w g + 1)

end TetrominoDeposition.FiniteRing.Large
