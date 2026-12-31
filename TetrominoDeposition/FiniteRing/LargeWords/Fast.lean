/-
Le Chen. L:large-words, gather a local bound and spread the stack gain. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.LargeWords.Right
public import TetrominoDeposition.FiniteRing.LargeWords.Slow
public import TetrominoDeposition.FiniteRing.SmallWords.Sweeps

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Large

open Graphical TetrominoDeposition.Ring

variable {L : ℕ} [NeZero L] {g : Mark}

lemma gather (hg : Cell.interacting g) (hw : Landing.width g < L) :
    ∃ v : List (Letter L), Local g v ∧ v.length = 2 * Landing.width g + 2 ∧
      ∀ (f : Surface L) y, y ∈ band L (-1) (2*w g+1) → f y ≤ run v f 0 := by
  let n := 2 * Landing.width g + 1
  let v := sweep g (0 : ZMod L) n
  obtain ⟨u,hu,ha,hf⟩ := right hg hw (-1) 1
  have hv : Local g v := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := sweep_mem.mp hp
    refine ⟨rfl, ?_⟩
    rw [zero_add]
    dsimp only [n] at hi
    simpa only [Int.cast_natCast] using (mem_band (L := L) (j := (i:ℤ))
      (by omega : -1 ≤ (i:ℤ)) (by unfold w; omega : (i:ℤ) ≤ 2 * w g))
  have hx : Local g u := by
    have := widths g
    intro p hp
    exact ⟨(ha p hp).1,sub_band le_rfl (by omega) (ha p hp).2⟩
  refine ⟨v ++ u,hv.append hx, ?_, ?_⟩
  · rw [List.length_append,hu,sweep_length]
  intro f y hy
  rw [run_append]
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  by_cases h : j = -1
  · subst j
    apply (run_grows (hv.fits hw) f _).trans
    apply hf
    simpa only [Int.cast_zero] using (mem_band (L := L) (j := 0)
      (by decide : (-1 : ℤ) ≤ 0) (by decide : (0:ℤ) ≤ -1 + ((1:ℕ):ℤ)))
  · refine le_trans ?_ (run_grows (hx.fits hw) (run v f) 0)
    have hn : j.toNat ≤ n := by unfold n; unfold w at hj₂; omega
    have hd := Small.down hg hw f 0 n 0 j.toNat (Nat.zero_le _) hn
    have e : (j.toNat : ZMod L) = (j : ZMod L) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j)]
    simpa only [zero_add, Nat.cast_zero, e] using hd

lemma fast (hg : Cell.interacting g) (hw : Landing.width g < L) {b : ℝ}
    (hs : ∀ f : Surface L, f 0 + 1 + ((depth g + 4 : ℕ):ℝ) * b ≤
      run (List.replicate (depth g + 4 + 1) (0,g)) f 0) :
    ∃ v : List (Letter L), Local g v ∧ v.length = 2 * (depth g + 1) ∧
      ∀ (f : Surface L) x, x ∈ band L 0 (2*w g) →
        ∀ y ∈ band L (-1) (2*w g+1),
          f y + 1 + ((depth g + 4 : ℕ):ℝ) * b ≤ run v f x := by
  obtain ⟨l,hl,nl,hget⟩ := gather hg hw
  obtain ⟨r,nr,hr,hgive⟩ := right hg hw 0 (2 * Landing.width g)
  have e : (0:ℤ) + ((2 * Landing.width g : ℕ) : ℤ) = 2 * w g := by
    unfold w
    omega
  rw [e] at hr hgive
  have hr' : Local g r := fun p hp =>
    ⟨(hr p hp).1,sub_band (by decide) le_rfl (hr p hp).2⟩
  let u := List.replicate (depth g + 4 + 1) ((0 : ZMod L),g)
  have hu : Local g u := by
    apply Local.repeat
    have := widths g
    simpa only [Int.cast_zero] using (mem_band (L := L) (j := 0)
      (by decide : (-1:ℤ) ≤ 0) (by omega : (0:ℤ) ≤ 2*w g))
  refine ⟨l ++ u ++ r,(hl.append hu).append hr', ?_, ?_⟩
  · simp only [u, List.length_append, List.length_replicate, nl, nr, depth]
    omega
  intro f x hx y hy
  rw [run_append, run_append]
  have hrx := hgive (run u (run l f)) x hx
  rw [Int.cast_zero] at hrx
  exact (add_le_add (add_le_add (hget f y hy) le_rfl) le_rfl).trans
    ((hs (run l f)).trans hrx)

end TetrominoDeposition.FiniteRing.Large
