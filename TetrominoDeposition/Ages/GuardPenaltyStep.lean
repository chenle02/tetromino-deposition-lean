/-
Le Chen. A guarded step at the first crossing and the guard after restart. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GridTest
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {ω : Ω}
  {e p s t u l ξ B w V b : ℝ} {x y : ℤ} {G : Finset ℝ} {F : Finset ℤ}

lemma score_instant (hn : good (X.N ω)) (hd : exactDepth (X.N ω)) (a w : ℝ) (y : ℤ) :
    X.score a 0 w y ω = 0 := by
  obtain ⟨x,k,hk,he⟩ := score_winner hn hd a 0 w y
  have hh : (X.slab a 0).val.2 = (X.slab a 0).val.1 := by
    simp [slab,moveWindow,initialWindow,physical]
  rw [hh] at hk
  obtain ⟨_,h⟩ := ((passage_coe hn le_rfl).mp hk).1
  obtain ⟨hx,hk'⟩ := route_same_time h
  simpa only [hx,hk',Int.cast_zero,mul_zero,sub_zero,sub_self,add_zero] using he

lemma crossAt_pos (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hB : 0 < B) (hp : 0 ≤ p) (hc : ω ∈ X.crossAt e u l ξ B F p) : 0 < p := by
  rcases hp.eq_or_lt with rfl | h
  · rcases hc with ⟨y,_,hy⟩ | ⟨y,_,hy⟩ <;>
      rw [score_instant hn hd,zero_mul,sub_zero] at hy <;> linarith only [hy,hB]
  · exact h

/-- A step whose preceding centred score is below the threshold can only
exceed it by the amount allowed by the guard. -/
lemma Guard.step (hg : X.Guard e w V B G y ω) (hn : good (X.N ω)) (hd : exactDepth (X.N ω))
    (hG : ∀ q ∈ G, q ∈ Icc 0 e) (hst : GridStep G s t)
    (hs : X.score (e-s) s w y ω - s*V ≤ 5*B) :
    X.score (e-t) t w y ω - t*V ≤ 6*B := by
  obtain ⟨x,hw⟩ := score_winner hn hd (e-t) t w y
  obtain ⟨z,c,b,hc,hb,he⟩ := hw.split_suffix hn (hG s hst.left).1 hst.le (hG t hst.right).2
  linarith only [he,hs,hb.le_score hn hd,hg s t hst z b hb x c hc]

lemma guarded.inherit (hg : X.guarded e u l ξ B G y ω) (hn : good (X.N ω))
    (hG : ∀ q ∈ G, q ∈ Icc 0 e) (hp : p ∈ G) (hb : X.HasScore (e-p) p u x y ω b) :
    X.guarded (e-p) u l ξ B (gridTail G p) x ω :=
  ⟨hg.1.inherit hn (hG p hp) (hb.add_tilt l) (gridTail_bounds hG p) (gridTail_step G p),
    hg.2.inherit hn (hG p hp) (hb.sub_tilt l) (gridTail_bounds hG p) (gridTail_step G p)⟩

end TetrominoDeposition.Ages.Diagram
