/-
Le Chen. Propagation of confinement along maximizing pieces, including ties. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapPiecesCut
public import TetrominoDeposition.Ages.Stationary
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {x y k : ℤ} {a t W q : ℝ} {cs : List ℤ}

/-- All maximizing cuts at a fixed terminal site lie inside the box. -/
def GapInside (X : Diagram Ω) (ω : Ω) (t W : ℝ) (y : ℤ) : Prop :=
  ∀ s ∈ Icc 0 t, ∀ i b, X.HasScore s (t-s) 0 i y ω b →
    X.score 0 s 0 i ω + b = X.score 0 t 0 y ω → |(i:ℝ)| ≤ W

lemma gap_inside (he : ω ∉ X.leaves t W) : X.GapInside ω t W 0 :=
  fun s hs i b hb h => le_of_not_gt fun hi => he ⟨s,hs,i,b,hi,hb,h⟩

lemma GapInside.start (h : X.GapInside ω (a+t) W y)
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hq : X.HasScore a t 0 x y ω q)
    (he : X.score 0 a 0 x ω + q = X.score 0 (a+t) 0 y ω) : |(x:ℝ)| ≤ W :=
  h a ⟨ha,le_add_of_nonneg_right ht⟩ x q (by rwa [add_sub_cancel_left]) he

/-- Any tied prefix can be joined to the same optimal last piece.
Optimality of the full score turns the joining inequality into equality. -/
lemma GapInside.inherit (h : X.GapInside ω (a+t) W y)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ht : 0 ≤ t)
    (hq : X.HasScore a t 0 x y ω q)
    (he : X.score 0 a 0 x ω + q = X.score 0 (a+t) 0 y ω) :
    X.GapInside ω a W x := by
  intro s hs i b hb h'
  have hs' := hs.2.trans (le_add_of_nonneg_right ht)
  have hq' : X.HasScore (s+(a-s)) t 0 x y ω q := by rwa [add_sub_cancel]
  obtain ⟨d,hd',hle⟩ := hb.join hq' hn hs.1 (sub_nonneg.mpr hs.2) ht
  rw [show a-s+t = a+t-s by linarith] at hd'
  exact h s ⟨hs.1,hs'⟩ i d hd' (le_antisymm (prefix_join hn hd hs.1 hs' hd')
    (by linarith only [he,h',hle]))

lemma GapInside.traces (h : X.GapInside ω (a+t) W y)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hr : Route (X.N ω) (marks (X.B ω)) (X.slab a t).val.1 y
      (Ioc (X.slab a t).val.1 (X.slab a t).val.2) cs x k)
    (he : X.score 0 a 0 x ω + (X.d*k-X.drift*t) = X.score 0 (a+t) 0 y ω) :
    confined W cs y := by
  intro j
  obtain ⟨s,hs,b,d,hb,hd',hle⟩ := gap_trace_split hn ha ht hr j
  have hs' := ha.trans hs.1
  exact h s ⟨hs',hs.2⟩ _ d hd' (le_antisymm (prefix_join hn hd hs' hs.2 hd')
    (by linarith only [he,hle,prefix_join hn hd ha hs.1 hb]))

lemma GapInside.box (h : X.GapInside ω (a+t) W y)
    (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (ha : 0 ≤ a) (ht : 0 ≤ t)
    (hy : |(y:ℝ)| ≤ W) (hq : X.HasScore a t 0 x y ω q)
    (he : X.score 0 a 0 x ω + q = X.score 0 (a+t) 0 y ω) :
    ω ∈ X.boxReward a t W q true ∪ X.boxReward a t W q false := by
  have hx := h.start ha ht hq he
  obtain ⟨k,hk,rfl⟩ := hq
  rw [zero_mul,add_zero] at he ⊢
  obtain ⟨cs,hr⟩ := ((passage_coe hn (X.slab a t).property).mp hk).1
  have hf := h.traces hn hd ha ht hr he
  rcases le_total y x with hxy | hxy
  · exact .inl ⟨x,y,hx,hy,hxy,cs,k,hr,hf,le_rfl⟩
  · exact .inr ⟨x,y,hx,hy,hxy,cs,k,hr,hf,le_rfl⟩

end TetrominoDeposition.Ages.Diagram
