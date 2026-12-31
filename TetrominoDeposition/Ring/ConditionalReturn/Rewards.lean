/-
Le Chen. Confined return rewards and the unrestricted flat height. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target
public import TetrominoDeposition.Ring.ConditionalLocal.WordExtend
public import TetrominoDeposition.Ring.Lift.Last
public import TetrominoDeposition.Ring.Walk

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring.Returns

open Graphical Lift Confined

variable {L : ℕ} {w : List (Letter L)} {r : ℝ}

lemma confined_finite (w : List (Letter L)) (x : ℤ) (r : ℝ) :
    (confinedWeights w x r).Finite := by
  apply ((paths_finite w x).image fun p => p.2.2).subset
  rintro q ⟨_,⟨zs,hw,_⟩,_⟩
  exact ⟨(zs,x,q),hw,rfl⟩

lemma confined_stay (w : List (Letter L)) (x : ℤ) (hr : 0 ≤ r) :
    ∃ q ∈ confinedWeights w x r, 0 ≤ q := by
  obtain ⟨q,hq,hp⟩ := word_stays w x
  refine ⟨q,⟨{x},hp,?_⟩,hq⟩
  intro y hy
  rw [mem_singleton_iff] at hy
  rwa [hy,sub_self,abs_zero]

lemma confined_greatest (w : List (Letter L)) (x : ℤ) (hr : 0 ≤ r) :
    IsGreatest (confinedWeights w x r) (sSup (confinedWeights w x r)) := by
  obtain ⟨q,hq,_⟩ := confined_stay w x hr
  have hn : (confinedWeights w x r).Nonempty := ⟨q,hq⟩
  exact hn.isGreatest_csSup (confined_finite w x r)

lemma confined_nonneg (w : List (Letter L)) (x : ℤ) (hr : 0 ≤ r) :
    0 ≤ sSup (confinedWeights w x r) := by
  obtain ⟨q,hq,h⟩ := confined_stay w x hr
  exact h.trans ((confined_greatest w x hr).2 hq)

private lemma flat_maximum (hw : Fits w) (x : ℤ) :
    IsGreatest ((fun p : List ℤ × ℤ × ℤ => (p.2.2 : ℝ)) '' Paths w x)
      (run w 0 (x : ZMod L)) := by
  simpa only [Pi.zero_apply,zero_add] using paths_top hw 0 x

lemma confined_le_run (hw : Fits w) (x : ℤ) (hr : 0 ≤ r) :
    ((sSup (confinedWeights w x r) : ℤ) : ℝ) ≤ run w 0 (x : ZMod L) := by
  obtain ⟨_,⟨zs,hp,_⟩,_⟩ := (confined_greatest w x hr).1
  exact (flat_maximum hw x).2 ⟨(zs,x,sSup (confinedWeights w x r)),hp,rfl⟩

/-- Distance zero is already witnessed at x, including on the empty word. -/
lemma wins_height (hw : Fits w) (x : ℤ) (m : ℝ) :
    wins (some ([x],0,0)) 0 0 m w ↔ m < run w 0 (x : ZMod L) := by
  have top := flat_maximum hw x
  constructor
  · rintro ⟨z,p,hp,⟨hz,_⟩,ha⟩
    obtain rfl := List.mem_singleton.mp hz
    have hq : m < (p.2.2 : ℝ) := by simpa using ha
    exact hq.trans_le (top.2 (mem_image_of_mem _ hp))
  · intro ha
    obtain ⟨p,hp,hq⟩ := top.1
    refine ⟨x,p,hp,⟨by simp,x,by simp,abs_nonneg _⟩,?_⟩
    rw [← hq] at ha
    simpa using ha

variable [NeZero L]

lemma word_fits (hL : 3 ≤ L) (n : Counts) (b : Cell.Bits) (t : Time) :
    Fits (word L n b t) := by
  intro a ha
  obtain ⟨e,he⟩ := word_cells L n b t a ha
  rw [he,cell_width]
  omega

lemma window_fits (hL : 3 ≤ L) (n : Counts) (b : Cell.Bits) (t u : Time) :
    Fits ((word L n b u).drop (total (sites L n) t)) :=
  fun a ha => word_fits hL n b u a (List.mem_of_mem_drop ha)

lemma ring_height (hL : 3 ≤ L) (n : Counts) (b : Cell.Bits) (t : Time) (x : ℤ) (m : ℝ) :
    onRing L t ([x],0,0) m n b ↔ m < run (word L n b t) 0 (x : ZMod L) :=
  wins_height (word_fits hL n b t) x m

end TetrominoDeposition.Ring.Returns
