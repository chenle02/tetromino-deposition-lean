/-
Le Chen. Dependence on the starting columns and the two path bounds. Book, Chapters 4 and 6.
-/
module

public import TetrominoDeposition.Ring.Chain
public import TetrominoDeposition.Ring.Walk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {L : ℕ} {w : List (Letter L)}
  {y x q : ℤ} {v : List ℤ}

/-- Count covered stays too. Only the identity rows disappear. -/
lemma walk_chain (h : Walk w y v x q) :
    ∃ k, Chain Cell.outputs Cell.inputs (w.map Prod.fst) y x k ∧
      |x-y| ≤ 4 * (k : ℤ) ∧ |q| ≤ 4 * (k : ℤ) := by
  induction w generalizing y v q with
  | nil =>
    rw [Walk] at h
    obtain ⟨_,rfl,rfl⟩ := h
    exact ⟨0,.nil _,by simp,by simp⟩
  | cons a w ih =>
    rw [Walk] at h
    obtain ⟨z,r,u,rfl,he,hw⟩ := h
    obtain ⟨k,hk,hx,hq⟩ := ih hw
    rcases he with ⟨b,hb,hy,c,hc,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · rw [lifted_column (a := a) hy] at hk
      have hb' := footprint_range a.2 b hb
      have hc' := readers_range hc
      obtain ⟨hd,hl,hu⟩ := (step_bounds a.2 b hb).2.2 c hc
      rw [abs_le] at hx hq hd
      refine ⟨k+1,?_,by rw [abs_le]; omega,by rw [abs_le]; omega⟩
      rw [← hy,List.map_cons]
      exact .take hb' hc' hk
    · exact ⟨k,.skip a.1 hk,hx,by simpa only [sub_zero] using hq⟩

lemma walk_both (h : Walk w.reverse y v x q) :
    ∃ k, reach .output (w.map Prod.fst) y x k ∧ reach .input (w.map Prod.fst) x y k ∧
      |x-y| ≤ 4 * (k : ℤ) ∧ |q| ≤ 4 * (k : ℤ) := by
  obtain ⟨k,hk,hd⟩ := walk_chain h
  rw [List.map_reverse] at hk
  exact ⟨k,hk,by simpa only [reach,List.reverse_reverse] using hk.reverse,hd⟩

variable [NeZero L]

lemma flat_depth (hw : Fits w) (z : ZMod L) :
    run w 0 z ≤ 4 * (depth .output (w.map Prod.fst) z : ℝ) := by
  obtain ⟨⟨u,y,r⟩,hu,he⟩ := (paths_top hw 0 z.val).1
  obtain ⟨k,hk,_,_,hr⟩ := walk_both (show Walk w.reverse z.val u y r from hu)
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Pi.zero_apply, zero_add] at he hk
  have hd := (seek_iff .output (w.map Prod.fst) z k).mp ⟨_,hk⟩
  rw [← he]
  have hb : r ≤ 4 * (depth .output (w.map Prod.fst) z : ℤ) := by
    rw [abs_le] at hr
    omega
  exact_mod_cast hb

lemma depends_on_chain (hw : Fits w) (z : ZMod L)
    (J : Set (ZMod L)) (h g : Surface L) (he : EqOn h g Jᶜ)
    (hne : run w h z ≠ run w g z) :
    ∃ k, ∃ x ∈ J, reach .output (w.map Prod.fst) z x k := by
  by_contra hn
  have hem : (fun p : List ℤ × ℤ × ℤ => h p.2.1 + (p.2.2 : ℝ)) '' Paths w z.val =
      (fun p : List ℤ × ℤ × ℤ => g p.2.1 + (p.2.2 : ℝ)) '' Paths w z.val := by
    apply Set.image_congr
    rintro ⟨u,y,r⟩ hu
    obtain ⟨k,hk,_⟩ := walk_both (show Walk w.reverse z.val u y r from hu)
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hk
    have hy : (y : ZMod L) ∈ Jᶜ := fun hj => hn ⟨k,y,hj,hk⟩
    exact congrArg (· + (r : ℝ)) (he hy)
  have hp := paths_top hw h z.val
  rw [hem] at hp
  apply hne
  simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using
    hp.unique (paths_top hw g z.val)

theorem search_bounds (L : ℕ) [NeZero L] : SearchBounds L := by
  refine ⟨offset_distance,fun w s x => ⟨depth_le s w x,seek_iff s w x⟩,fun w => ?_⟩
  exact ⟨fun _ _ _ _ h => walk_both h,
    fun hw z => ⟨flat_depth hw z,depends_on_chain hw z⟩⟩

end TetrominoDeposition.Ring
