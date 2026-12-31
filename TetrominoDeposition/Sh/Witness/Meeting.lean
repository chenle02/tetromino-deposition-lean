/-
Le Chen. T:sh-order, I12c. A counted insertion supplies both slacks and a strict price.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Labels
public import TetrominoDeposition.Sh.Witness.Insertion

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

lemma count_le (d : Datum) : d.Y ≤ 2 := by
  unfold Datum.Y Bar.meetCount
  split_ifs <;> norm_num

lemma counted (hy : 0 < d.Y) :
    ∃ i : ℤ, |i-d.o.2| ≤ 1 ∧
      Bar.posA (extra d i) edgeMarks d.H (uprightOffers d.list) d.r = d.o.2 ∧
      Bar.posJ (extra d i) edgeMarks d.H (uprightOffers d.list) d.r = d.o.2+1 := by
  unfold Datum.Y Bar.meetCount at hy
  split at hy
  · next h => exact ⟨d.o.2,by simp,h.1,h.2.1⟩
  split at hy
  · next h => exact ⟨d.o.2+1,by simp,h.1,h.2.1⟩
  norm_num at hy

lemma insertion_price (hq : d.Quiet) (hy : 0 < d.Y) :
    (d.data.prices d.o.2).Nonempty ∧
      ∀ R, 0 ≤ R → Near d R → d.Slack (5*R+5) := by
  obtain ⟨i,hi,ha,hj⟩ := counted hy
  rw [← single_pos] at hj
  have hg := good_extra hq i
  have hr := (cut_range hq).2.le
  obtain ⟨h₁,h₂⟩ := rightmost hg hr ha
  obtain ⟨h₃,_⟩ := rightmost hg hr hj
  have h₄ := val_le hg hr (Exchange.single d.list) d.o.2
  rw [arr_extra hq] at h₁ h₂
  rw [arr_extra hq,arr_single] at h₃ h₄
  have hA : d.Active := by
    constructor
    · refine unbot fun e => ?_
      rw [← high_coe hg] at h₁
      change arr d.m d.r d.H d.list d.o.2 = ⊥ at e
      rw [e,WithBot.bot_add] at h₁
      exact WithBot.coe_ne_bot h₁.symm
    · refine unbot fun e => ?_
      rw [← high_coe hg] at h₃
      change quarter (pval d.m edgeMarks d.r d.H (d.o.2+1) d.list.j) = ⊥ at e
      rw [e,WithBot.bot_add] at h₃
      exact WithBot.coe_ne_bot h₃.symm
  have hA₁ : arr d.m d.r d.H d.list d.o.2 = ↑d.A := hA.1
  have hA₂ : quarter (pval d.m edgeMarks d.r d.H (d.o.2+1) d.list.j) = ↑d.B := hA.2
  rw [hA₁,← WithBot.coe_add] at h₁
  rw [hA₂,← WithBot.coe_add] at h₃
  refine ⟨has_price (h₀ := cont (extra d i) d.r d.o.2) (h₁ := cont (extra d i) d.r (d.o.2+1))
    hA (h₂.trans_eq h₁.symm) (h₄.trans_eq h₃.symm),?_⟩
  intro R hR hn
  have hl := (high_mono hq d.list i).trans_eq h₁.symm
  have hu := (high_mono hq (Exchange.single d.list) i).trans_eq h₃.symm
  rw [← high_coe hq.1,WithBot.coe_le_coe] at hl hu
  rw [high_single] at hu
  change d.data.M ≤ _ at hl
  change d.data.J ≤ _ at hu
  exact ⟨by linarith only [hl,hR,down hq hR hn hi d.o.2],
    by linarith only [hu,hR,down hq hR hn hi (d.o.2+1)]⟩

end TetrominoDeposition.Sh.Upright.Witness
