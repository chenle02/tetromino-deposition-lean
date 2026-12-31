/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.Switch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

open Diameter (slab)

variable {S : Scales} {g : ℝ → ℝ} {X : Cell.AxisZ} {n : Counts}
    {T r A D δ C C' q l : ℝ} {k m : ℕ}

def Fits (S : Scales) (C C' T r A D : ℝ) (k m : ℕ) : Prop :=
  ∀ i j : ℤ, |(i:ℝ)| ≤ S.W r → |(j:ℝ)-i| ≤ (A+2)*S.W r →
    let U := Interior.allowance S T 0 (4*Real.log T) r i j
    C*U^k ≤ r ∧ A*S.B r + (1+1/8)*(C' * S.B r * (1+|(j:ℝ)-i| / S.W r)^m) +
      C * S.errB r * U^k ≤ D

lemma connector (hr : 0 < r) (ht : r ≤ T) (hδ : δ ≤ q)
    (hcone : (A+2)*S.W r ≤ δ*r)
    (hf : Fits S C C' T r A D k m)
    (hshape : ∀ d : ℝ, |d| ≤ δ*r →
      r * Dual.phi g (d/r) ≤ C' * S.B r * (1+|d| / S.W r)^m)
    (hc : CostComparison S g q l (1/8) C k 0 T 0 (4*Real.log T) n)
    (i j : ℤ) (hi : |(i:ℝ)| ≤ S.W r) (hj : |(j:ℝ)-i| ≤ (A+2)*S.W r) :
    connect (g 0) n (before (-T)) (restart T r) i j (D - A*S.B r) := by
  have hd := hj.trans hcone
  obtain ⟨h₀,h₁,_⟩ := restart_inside hr ht
  have h₂ := (hc _ _ h₀ h₁ i j).2
  have hh : time (restart T r) - time (before (-T)) = r := by
    change -T + r - -T = r
    ring
  rw [hh] at h₂
  obtain ⟨hfit,hbudget⟩ := hf i j hi hj
  obtain ⟨p,hp,hx,hy,hcost⟩ := h₂
    (hd.trans (mul_le_mul_of_nonneg_right hδ hr.le)) hfit
  refine ⟨p,hp,hx,hy,hcost.trans ?_⟩
  linarith only [hbudget,hshape _ hd]

lemma oscillation (hs : S.Physical g) (hr : S.t₀ ≤ r) (ht : r ≤ T)
    (hm : Matches T X n)
    (he : ∀ x : ℤ, |(x:ℝ)| ≤ S.W r →
      EntryBounds S (g 0) r 1 A n (before (-T)) (after 0) x none)
    (hj : ∀ i j : ℤ, |(i:ℝ)| ≤ S.W r → |(j:ℝ)-i| ≤ (A+2)*S.W r →
      connect (g 0) n (before (-T)) (restart T r) i j (D - A*S.B r)) :
    ∃ G : ℤ → ℝ, (∀ x ∈ siteWindow 0 (S.W r), BestFrom (slab 0 T X) x (G x)) ∧
      ∀ x ∈ siteWindow 0 (S.W r), ∀ y ∈ siteWindow 0 (S.W r), G x - G y ≤ D := by
  have hh {x : ℤ} (hx : x ∈ siteWindow 0 (S.W r)) : |(x:ℝ)| ≤ S.W r := by
    simpa only [siteWindow,mem_ofPred_eq,sub_zero] using hx
  have ha := fun x (hx : x ∈ siteWindow 0 (S.W r)) => attained_entry (he x (hh hx))
  choose! G hg using ha
  refine ⟨G,fun x hx => hm.best (hg x hx),?_⟩
  intro x hx y hy
  exact gap hs hr ht (he x (hh hx)) (hh hx) (hh hy) (hg x hx) (hg y hy)
    (fun j => hj y j (hh hy))

end TetrominoDeposition.Sh.Upright.Trace.Meet
