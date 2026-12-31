/- Le Chen. IV.3. Square decisions pay one for every step. Adapted from this repository's
Shells/Diameter. Source modules: AssembleReady, Assemble. Book, Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Data
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.Cut.Frame
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Ramp.Cut

open Shells hiding Scores Contender Maximum Attained
open Cell (AxisZ)
open Shells.Variables (Scales)
open Anchor (pay)
open Refill (cost)
open Shells.Diameter (Layout Region ClockLaw panel slab panelLength numPanels eta power_width_pos power_width_mono power_width_linear power_pos assemble_window PowerBounds)

universe u

section

def assemble (S : Scales) (v a M s d J K u : ℝ) (c : Layer) : Frame :=
  ⟨S,v,a,s*M,s,c,u,panelLength M d s,numPanels M d,K,Diameter.radius S M d s,
    M^d*S.W s,M^(eta S d),M^(J+4)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {M s d J Z : ℝ}

lemma assemble_ready (D : Data Ω) (hM : 3 ≤ M) (hs : D.S.t₀ ≤ s)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J) (hZ : 1 ≤ Z)
    (hP : PowerBounds D.S M d s Z) (a K : ℝ) (c : Layer)
    (hc : c ∈ Icc (before a) (after (a+s*M))) (hl : IsLayer none c) :
    ∃ u, (assemble D.S D.v a M s d J K u c).Ready := by
  have hs' := zero_lt_one.trans_le (D.physical.t₀_ge.trans hs)
  have ht := hs'.trans_le hP.long
  have hW := power_width_pos D.physical ht
  obtain ⟨u,hleft,hright,hcut⟩ := assemble_window hc
    (mul_nonneg (Nat.cast_nonneg _) ht.le) hP.span
  refine ⟨u,hs',hP.long,hP.one,D.physical.pos s hs',hW,?_,hP.small,hP.slack,
    hP.range_le,hP.cost_le,hleft,hright,hcut,hl,?_⟩
  · have hz : 2 ≤ 2*Z := by linarith
    exact (mul_le_mul_of_nonneg_right hz hW.le).trans hP.wide
  · have hm : 1 ≤ M := by linarith
    have he : d ≤ J+4 := by linarith only [hJ,hd.2.trans_le (min_le_right _ _)]
    exact (Real.one_le_rpow hm hd.1.le).trans (Real.rpow_le_rpow_of_exponent_le hm he)

end

section

variable {Ω : Type*} [MeasurableSpace Ω] {M s d J Z H : ℝ}

private lemma budget {e : ℝ} (hM : 3 ≤ M) (hJ : 1 ≤ J) (he : e < 1) :
    (M^J + M^e)*M ≤ M^(J+4)-1 := by
  have hm : 1 ≤ M := by linarith
  have hm' := zero_lt_one.trans_le hm
  have hu := Real.one_le_rpow hm (by linarith : 0 ≤ J+1)
  have h₁ := hM.trans (Real.self_le_rpow_of_one_le hm (by norm_num : (1:ℝ) ≤ 3))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hu)
  rw [← Real.rpow_add hm',show J+1+3 = J+4 by linarith] at h₂
  rw [Real.rpow_add_one hm'.ne'] at hu h₂
  have h₃ := Real.rpow_le_rpow_of_exponent_le hm (he.le.trans hJ)
  linarith only [hu,h₂,mul_le_mul_of_nonneg_right h₃ hm'.le]

private lemma priced_start {n : ℕ} {l : Layout n} {r : Fin n → ℝ} {q : History}
    {P : History → Prop} {A U y : ℝ} (hfit : l.fits A U) (hU : U ≤ A)
    (hq : Scores P (l.price r) q y) : |(q.start:ℝ)| ≤ A := by
  obtain ⟨_,i,hi,_⟩ := scores_iff.mp hq
  cases l with
  | free site =>
    change site i = q.start at hi
    rw [← hi]
    exact hfit i
  | pairs ends =>
    change ends i = (q.start,q.finish) at hi
    have h := (hfit i).1.trans hU
    rw [hi] at h
    exact h

lemma assemble_start (D : Data Ω) (hM : 3 ≤ M) (hs : D.S.t₀ ≤ s)
    (hd : d ∈ Ioo (0:ℝ) (min D.S.a (1/4))) (hJ : 1 ≤ J)
    (hP : PowerBounds D.S M d s Z) (hH : H ≤ M^J) {n : ℕ} {l : Layout n}
    (hfit : l.fits (M^J * D.W (s*M)) (H*D.W (s*M))) {a K u : ℝ} {c : Layer}
    (r : Fin n → ℝ) :
    let F := assemble D.S D.v a M s d J K u c
    ∀ X q y, Scores (slab F.a F.T X) (l.price r) q y →
      |(q.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W := by
  intro F X q y hq
  have hm : 0 < M := by linarith
  have hs' := zero_lt_one.trans_le (D.physical.t₀_ge.trans hs)
  have hT := le_mul_of_one_le_right hs'.le (by linarith : 1 ≤ M)
  have hW := power_width_pos D.physical (hs'.trans_le hT)
  have hq' := priced_start hfit (mul_le_mul_of_nonneg_right hH hW.le) hq
  have hw := power_width_linear D.physical hs hT
  rw [mul_div_cancel_left₀ _ hs'.ne'] at hw
  have hw' := hw.trans (mul_le_mul_of_nonneg_left
    (power_width_mono D.physical hs' hP.long) hm.le)
  have hb := budget hM hJ (power_pos D.physical hd).2.2.2.2
  have hp := add_nonneg (Real.rpow_nonneg hm.le J) (Real.rpow_nonneg hm.le (eta D.S d))
  calc
    _ ≤ (M^J + M^(eta D.S d))*D.W (s*M) := by
      rw [add_mul]
      exact add_le_add hq' le_rfl
    _ ≤ (M^J + M^(eta D.S d))*(M*D.W (panelLength M d s)) := mul_le_mul_of_nonneg_left hw' hp
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (power_width_pos D.physical (hs'.trans_le hP.long)).le

end

end TetrominoDeposition.Sh.Ramp.Cut
