/-
Le Chen. L:large-words. Two short lists of the same mark on a ring of size at least ten. Book,
Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.LargeWords.Heavy
public import TetrominoDeposition.FiniteRing.LargeWords.Stack
public import TetrominoDeposition.FiniteRing.LargeWords.Fast

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace TetrominoDeposition.FiniteRing

open Graphical TetrominoDeposition.Ring Large

private lemma constant_marks {L : ℕ} {g : Mark} {v : List (Letter L)} (h : Local g v) :
    v.map Prod.snd = List.replicate v.length g := by
  rw [← List.length_map (f := Prod.snd) (as := v)]
  apply List.eq_replicate_length.mpr
  intro m hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact (h p hp).1

theorem largeWords : LargeWords := by
  intro L _ μ _ ha hl hp
  refine ⟨exists_heavy μ, ?_⟩
  intro g h
  have hw : Landing.width g < L :=
    ha.2 g (fun hz => ((div_pos hp (by norm_num : (0:ℝ) < 38)).trans_le h.2).ne'
      ((measureReal_eq_zero_iff (measure_ne_top μ _)).mpr hz))
  obtain ⟨b,hb,stackBounds⟩ := stack h.1 hw
  obtain ⟨v,hv,nv,up⟩ := fast h.1 hw (b := b) (fun f => (stackBounds 0 (depth g + 4) f).1)
  obtain ⟨u,hu,write,nu,low⟩ := slow (g := g) hl hb
    (fun a f => (stackBounds a (depth g) f).2)
  have both := hv.append hu
  have hw' := widths g
  have len : v.length = u.length := nv.trans nu.symm
  refine ⟨v,u, ?_, separate both, ?_, fun p h => (both p h).1⟩
  · refine ⟨by omega, len, ?_, ?_, write, ⟨-6,3*w g + 1,by omega,by omega,rfl⟩,
      fun p h => sub_band (by decide) (by unfold w; omega) (both p h).2, ?_⟩
    · rw [constant_marks hv, constant_marks hu, len]
    · simpa only [Int.cast_zero] using
        (mem_band (L := L) (j := 0) le_rfl (by omega : (0:ℤ) ≤ 2*w g))
    intro f
    have gap (x : ZMod L) (hx : x ∈ band L 0 (2*w g)) : run u f x + 1 ≤ run v f x := by
      -- Use the upper bound on all relevant inputs furnished by this output.
      let M := run v f x - 1 - ((depth g + 4 : ℕ):ℝ) * b
      have hm : ∀ y ∈ band L (-1) (2*w g+1), f y ≤ M := by
        intro y hy
        dsimp only [M]
        linarith [up f x hx y hy]
      have e := low f M hm x hx
      dsimp only [M] at e
      push_cast at e
      linarith
    refine ⟨run_grows (hu.fits hw) f, fun x => ?_, gap⟩
    by_cases hx : x ∈ band L 0 (2*w g)
    · exact (le_add_of_nonneg_right zero_le_one).trans (gap x hx)
    · rw [same write f x hx]
      exact run_grows (hv.fits hw) f x
  · unfold w at hw'
    unfold depth at nv
    omega

end TetrominoDeposition.FiniteRing
