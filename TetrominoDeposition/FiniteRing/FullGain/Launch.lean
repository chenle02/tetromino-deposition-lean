/-
Le Chen. The cost of a missing displacement. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.FullGainTarget
public import TetrominoDeposition.Ring.Launch
public import TetrominoDeposition.Landing.Offsets

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Gain

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {g : Mark}

lemma height_one (g : Mark) : 1 ≤ (pieceHeight g : ℝ) := by
  exact_mod_cast (show 1 ≤ pieceHeight g by unfold pieceHeight; omega)

/-- If an integer reward falls short it loses a whole unit. Full reward
requires both a top cell and a bottom cell, even under the edge rule. -/
lemma reward {j c : ℤ} (hj : j ∈ footprint g) (hc : c ∈ readers g) :
    (weight g j c : ℝ) ≤ pieceHeight g - (1:ℝ) ∨
      ((weight g j c : ℝ) = pieceHeight g ∧
       (j, pieceHeight g - 1) ∈ piece g.1 ∧ (c, 0) ∈ piece g.1) := by
  have hn : (rows g j).Nonempty := by
    obtain ⟨⟨i,r⟩,hz,e⟩ := Finset.mem_image.mp hj
    change i = j at e
    exact ⟨r, Landing.row_iff.mpr (e ▸ hz)⟩
  obtain ⟨r,hr,he⟩ := (rows g j).exists_mem_eq_sup hn id
  have hcell := Landing.row_iff.mp hr
  have hr' : r ≤ (piece g.1).sup Prod.snd := Finset.le_sup (f := Prod.snd) hcell
  have hw : weight g j c = 1 + (r:ℤ) - cost g c := by simp [weight, he]
  by_cases ht : weight g j c ≤ (pieceHeight g : ℤ) - 1
  · left
    exact_mod_cast ht
  right
  have h0 : cost g c = 0 := by unfold pieceHeight at ht; omega
  have h1 : weight g j c = (pieceHeight g : ℤ) := by unfold pieceHeight at ht ⊢; omega
  have h2 : pieceHeight g - 1 = r := by unfold pieceHeight at h1 ⊢; omega
  refine ⟨by exact_mod_cast h1, h2.symm ▸ hcell, ?_⟩
  have hu := Landing.cost_attained hc
  rw [h0] at hu
  rcases Landing.cost_source hu with h | ⟨_,_,_,_,_,_,e⟩
  · exact h
  · omega

/-- Record the input and output offsets if the new value is within
one unit of the largest possible new height. -/
lemma near {a : Letter L} (hw : Landing.width a.2 < L) (f : Surface L) (x : ZMod L)
    (hx : peak f + pieceHeight a.2 - 1 < launch f a x) :
    ∃ j c : ℤ, a.1 + j = x ∧ (j,pieceHeight a.2 - 1) ∈ piece a.2.1 ∧
      (c,0) ∈ piece a.2.1 ∧ launch f a x = f (a.1+c) + pieceHeight a.2 := by
  by_cases h : ∃ j ∈ footprint a.2, a.1 + j = x
  · obtain ⟨j,hj,rfl⟩ := h
    obtain ⟨⟨c,hc,he⟩,_⟩ := Cell.real_row hj (fun i => f (a.1+i))
    rw [on_foot hw hj, ← he] at hx ⊢
    rcases reward hj hc with ht | ⟨ht,hj',hc'⟩
    · linarith [le_peak f (a.1+c)]
    · exact ⟨j,c,rfl,hj',hc',by simp only [ht]⟩
  · push Not at h
    rw [off_foot a f x h] at hx
    linarith [le_peak f x, height_one a.2]

lemma bound {a : Letter L} (hw : Landing.width a.2 < L) (f : Surface L) (x : ZMod L) :
    launch f a x ≤ peak f + pieceHeight a.2 := by
  by_cases hx : peak f + pieceHeight a.2 - 1 < launch f a x
  · obtain ⟨_,c,_,_,_,he⟩ := near hw f x hx
    exact he.le.trans (add_le_add (le_peak f (a.1+c)) le_rfl)
  · linarith

lemma two (hw : Landing.width g < L) (b : ZMod L) (hb : b ∉ differences L g)
    (f : Surface L) :
    peak (run [(0,g),(b,g)] f) ≤ peak f + 2 * (pieceHeight g : ℝ) - 1 := by
  let F := launch f (0,g)
  have h₁ : peak F ≤ peak f + pieceHeight g := by
    obtain ⟨x,hx⟩ := peak_attained F
    exact hx.le.trans (bound (a := (0,g)) hw f x)
  change peak (launch F (b,g)) ≤ _
  obtain ⟨x,hx⟩ := peak_attained (launch F (b,g))
  rw [hx]
  by_contra! h
  have h₂ : peak F + pieceHeight g - 1 < launch F (b,g) x := by linarith
  obtain ⟨_,c,_,_,hc,he⟩ := near (a := (b,g)) hw F x h₂
  change launch F (b,g) x = F (b+c) + pieceHeight g at he
  have h₃ : peak f + pieceHeight g - 1 < F (b+c) := by linarith
  obtain ⟨j,_,hj,ht,_,_⟩ := near (a := (0,g)) hw f (b+c) h₃
  change (0 : ZMod L) + j = b+c at hj
  exact hb ⟨j,c,ht,hc,by rw [Int.cast_sub, ← zero_add (j : ZMod L), hj, add_sub_cancel_right]⟩

end TetrominoDeposition.FiniteRing.Gain
