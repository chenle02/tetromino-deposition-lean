/-
Le Chen. Localization of an insertion by the incoming chain of a maximizer. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.SearchClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical

/-- All residues with a representative in the indicated symmetric interval. -/
def nearSites (L R : ℕ) : Finset (ZMod L) :=
  (Finset.Icc (-(R : ℤ)) (R : ℤ)).image (fun i : ℤ => (i : ZMod L))

lemma card_nearSites (L R : ℕ) : (nearSites L R).card ≤ 2*R+1 := by
  unfold nearSites
  refine Finset.card_image_le.trans ?_
  rw [Int.card_Icc]
  omega

lemma nearSites_mono {L R S : ℕ} (h : R ≤ S) : nearSites L R ⊆ nearSites L S := by
  unfold nearSites
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_image.mpr ⟨i,Finset.mem_Icc.mpr (by omega),rfl⟩

variable {L : ℕ} [NeZero L] {a : Letter L} {w : List (Letter L)}
  {x : ZMod L} {k : ℕ} {h : Surface L}

/-- A maximizing walk for the larger output must start where the
inserted launch changed the input. Keep its lift across all seams. -/
lemma insertion_near (hw : Fits w) (hinc : run w h x < run w (launch h a) x) :
    x-a.1 ∈ nearSites L (4 * depth .output (w.map Prod.fst) x + 3) := by
  obtain ⟨⟨v,y,q⟩,hp,he⟩ := (paths_top hw (launch h a) x.val).1
  have hb := (paths_top hw h x.val).2 (mem_image_of_mem _ hp)
  obtain ⟨m,hm,_,hd,_⟩ := walk_both (show Walk w.reverse x.val v y q from hp)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at he hb hm
  change launch h a y + (q : ℝ) = run w (launch h a) x at he
  change h y + (q : ℝ) ≤ run w h x at hb
  have hm' := (seek_iff .output (w.map Prod.fst) x m).mp ⟨_,hm⟩
  have hc : ∃ j ∈ footprint a.2, a.1 + j = (y : ZMod L) := by
    by_contra hn
    push Not at hn
    rw [off_foot a h _ hn] at he
    exact hinc.not_ge (he.ge.trans hb)
  obtain ⟨j,hj,hjy⟩ := hc
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (footprint_range _ _ hj)
  rw [abs_le] at hd
  unfold nearSites
  refine Finset.mem_image.mpr ⟨(x.val : ℤ)-y+j,Finset.mem_Icc.mpr (by omega),?_⟩
  rw [Int.cast_add,Int.cast_sub,Int.cast_natCast,ZMod.natCast_zmod_val]
  apply eq_sub_iff_add_eq.mpr
  rw [add_assoc,add_comm (j : ZMod L),hjy,sub_add_cancel]

lemma far_site_eq (ha : Landing.width a.2 < L) (hw : Fits w)
    (hfar : x-a.1 ∉ nearSites L (4*k+3)) (hd : depth .output (w.map Prod.fst) x ≤ k) :
    run w h x = run w (launch h a) x := by
  apply le_antisymm
  · simpa only [add_zero] using run_compare hw h (launch h a) 0
      (fun z => by simpa only [add_zero] using launch_grows (a := a) ha h z) x
  · apply le_of_not_gt
    intro hinc
    have hr : 4 * depth .output (w.map Prod.fst) x + 3 ≤ 4*k+3 := by omega
    exact hfar (nearSites_mono hr (insertion_near hw hinc))

lemma far_site_depth (ha : Landing.width a.2 < L) (hw : Fits w)
    (hfar : x-a.1 ∉ nearSites L (4*k+3)) (hinc : run w h x < run w (launch h a) x) :
    k ≤ depth .output (w.map Prod.fst) x := by
  exact le_of_not_gt fun hd => hinc.ne (far_site_eq (a := a) ha hw hfar hd.le)

end TetrominoDeposition.Ring
