/-
Le Chen. The outer pieces of two old near-maximal paths which stay in the window
and are apart before the entrance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsFilled
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Count

variable {X X₀ : AxisZ} {v N r W C C₀ K b h u : ℝ} {f : Rewards} {p : Bool → History} {y : ℤ}

theorem OldWitness.of_paths (hx : Cutting X) (hr : Room N r (u,(y:ℝ)))
    (hX : Scale v r W b K C₀ X₀) (hs : SeenFrom u y X₀ X) (hat : Reached N X f)
    (hp : ∀ j, Contender (whole N X) (price f j) h (p j))
    (hw : ∀ j c, (p j).On none c → time c ∈ Icc (u-8*r) (u+8*r) →
      (p j).site c ∈ siteWindow (y:ℝ) (C*W))
    (hC : C ≤ K)
    (ha : ∀ c, IsLayer none c → before 0 ≤ c → c ≤ entrance r (u,(y:ℝ)) →
      (p false).site c ≠ (p true).site c) :
    ∃ s t, OldWitness v N r W K C (h + C₀*b) u y X f
      (fun j => pre (p j) (entrance r (u,(y:ℝ)))) (fun j => post (p j) (exitLayer r (u,(y:ℝ))))
      (fun j => (p j).site (entrance r (u,(y:ℝ)))) (fun j => (p j).site (exitLayer r (u,(y:ℝ))))
      s t := by
  have hr0 := hr.pos
  choose m hm using hat
  have hq (j) := charge_of_contender (hm j) (hp j) v
  choose hP s t hS hT hl using hq
  have e1 : time (entrance r (u,(y:ℝ))) = u-2*r := rfl
  have e2 : time (exitLayer r (u,(y:ℝ))) = u+2*r := rfl
  have i1 : IsLayer none (entrance r (u,(y:ℝ))) := .inl rfl
  have i2 : IsLayer none (exitLayer r (u,(y:ℝ))) := .inr (.inl rfl)
  have hin (j) := hr.inside (hP j)
  have sp (j) := whole_split hx (hP j) i1 i2 (hin j) v
  have hCW := mul_le_mul_of_nonneg_right hC hX.width
  have n1 (j) := hw j _ ⟨i1,(hin j).1,(hin j).2.1.trans (hin j).2.2⟩
    (by rw [e1]; constructor <;> linarith)
  have n2 (j) := hw j _ ⟨i2,(hin j).1.trans (hin j).2.1,(hin j).2.2⟩
    (by rw [e2]; constructor <;> linarith)
  -- sites of the pieces are those of the whole path
  have sl (j c) (hc : (pre (p j) (entrance r (u,(y:ℝ)))).On none c) :
      (p j).On none c ∧ (pre (p j) (entrance r (u,(y:ℝ)))).site c = (p j).site c := by
    have hh := (hx.1 (p j) none (hP j).1 _ _ (hP j).1.1 i1
      ⟨le_rfl,(hin j).1,(hin j).2.1.trans (hin j).2.2⟩).2 c hc.2
    exact ⟨⟨hc.1,hc.2.1,hc.2.2.trans ((hin j).2.1.trans (hin j).2.2)⟩,hh⟩
  have sr (j c) (hc : (post (p j) (exitLayer r (u,(y:ℝ)))).On none c) :
      (p j).On none c ∧ (post (p j) (exitLayer r (u,(y:ℝ)))).site c = (p j).site c := by
    have hh := (hx.1 (p j) none (hP j).1 _ _ i2 (hP j).1.2.1
      ⟨(hin j).1.trans (hin j).2.1,(hin j).2.2,le_rfl⟩).2 c hc.2
    exact ⟨⟨hc.1,((hin j).1.trans (hin j).2.1).trans hc.2.1,hc.2.2⟩,hh⟩
  refine ⟨s,t,⟨fun j => ⟨?_,?_,?_,?_,?_,?_⟩,fun j => (n1 j).trans hCW,
    fun j => (n2 j).trans hCW,fun j => ⟨m j,hm j,?_⟩,?_⟩⟩
  · obtain ⟨q1,q2,q3,q4⟩ := (sp j).1; exact ⟨q1,rfl,q3,q4⟩
  · obtain ⟨q1,q2,q3,q4⟩ := (sp j).2.1; exact ⟨q1,q2,rfl,q4⟩
  · exact (sp j).1.start.symm ▸ hS j
  · exact (sp j).2.1.finish.symm ▸ hT j
  · intro c hc ht; rw [(sl j c hc).2]; exact hw j c (sl j c hc).1 ht
  · intro c hc ht; rw [(sr j c hc).2]; exact hw j c (sr j c hc).1 ht
  · obtain ⟨q1,q2,q3⟩ := Diameter.splice_restrict hx (hP j).1 i1 i2 (hin j)
    have hg := hX.short_gain hs (a := entrance r (u,(y:ℝ))) (c := exitLayer r (u,(y:ℝ)))
      (by rw [e1]; exact abs_le.mpr ⟨by linarith,by linarith⟩)
      (by rw [e2]; exact abs_le.mpr ⟨by linarith,by linarith⟩) q1
      (by rw [q2]; exact (n1 j).trans hCW)
    have h3 := (sp j).2.2
    have h4 := hl j
    linarith
  · intro c hc h0 hle
    have hh (j) := (sl j c ⟨hc,(sp j).1.path.2.1.trans_le h0,
      hle.trans_eq (sp j).1.path.2.2.symm⟩).2
    rw [hh,hh]
    exact ha c hc h0 hle

end TetrominoDeposition.Exchange
