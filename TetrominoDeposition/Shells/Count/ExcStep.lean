/-
Le Chen. Both layers at a used launch and the one-site step bound. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Target
public import TetrominoDeposition.Shells.Interior.PackStep
public import TetrominoDeposition.Shells.Interior.CertRetime
public import TetrominoDeposition.Shells.Transfers.Trim
public import TetrominoDeposition.Shells.Diameter.SpliceCut
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {Y : AxisZ} {p : History} {t y W : ℝ}

lemma lower {A : Set ℝ} (ha : A.Finite) (h : A.Nonempty) : ∃ t, IsLeast A t := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨t,ht,hle⟩ := ha.toFinset.exists_min_image id ⟨i,ha.mem_toFinset.mpr hi⟩
  exact ⟨t,ha.mem_toFinset.mp ht,fun _ hs => hle _ (ha.mem_toFinset.mpr hs)⟩

lemma upper {A : Set ℝ} (ha : A.Finite) (h : A.Nonempty) : ∃ t, IsGreatest A t := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨t,ht,hle⟩ := ha.toFinset.exists_max_image id ⟨i,ha.mem_toFinset.mpr hi⟩
  exact ⟨t,ha.mem_toFinset.mp ht,fun _ hs => hle _ (ha.mem_toFinset.mpr hs)⟩

lemma post_eq {q : History} (hq : q.Across Y none (before t) (after t))
    (d : Decision) (hd : d ∈ q.steps) : d.post = after t := by
  obtain ⟨_,hb,c,hc,hr⟩ := hq.1.2.2.2.2.1 d hd
  obtain ⟨s,e,_,rfl,he,_⟩ := Diameter.splice_required.mp hr
  have hs := Diameter.splice_instant_eq (hq.2.1.symm.trans_le hc)
    (he.symm.trans_le (hb.trans_eq hq.2.2))
  exact he.trans (congrArg after hs)

lemma step (hy : Cutting Y) (hp : p.Valid Y none)
    (hl : p.first ≤ before t) (hr : after t ≤ p.last) :
    |(p.site (after t):ℝ)-p.site (before t)| ≤ 1 := by
  let q := p.restrict (before t) (after t)
  obtain ⟨hq,ha,hb⟩ := splice_restrict hy hp (.inl rfl) (.inr (.inl rfl))
    ⟨hl,(splice_before_lt_after t).le,hr⟩
  have hm : Interior.Pack.OnePost (fun _ : Unit => q) :=
    fun _ d hd _ e he => (post_eq hq d hd).trans (post_eq hq e he).symm
  rw [← ha,← hb]
  change |(q.finish:ℝ) - q.start| ≤ 1
  rcases hm.cases (fun _ => hq.1) () with h|⟨d,_,_,h₁,h₂,h⟩
  · rw [show q.finish = q.start from h]
    simp
  · rw [show q.finish = q.start + d.move from h,Int.cast_add,add_sub_cancel_left]
    exact abs_le.mpr ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩

lemma step_window {i j : ℤ} (hi : i ∈ siteWindow y W) (h : |(j:ℝ)-i| ≤ 1) :
    j ∈ siteWindow y (W+1) := by
  change |(i:ℝ)-y| ≤ W at hi
  change |(j:ℝ)-y| ≤ W+1
  linarith only [hi,h,abs_sub_le (j:ℝ) (i:ℝ) y]

end Exc

end TetrominoDeposition.Shells.Count
