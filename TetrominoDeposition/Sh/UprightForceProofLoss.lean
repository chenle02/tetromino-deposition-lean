/-
Le Chen. T:sh-order, I10f. Forcing an arbitrary loss. Scale choice adapted from
Shells.ForceProof. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofCombine
public import TetrominoDeposition.Sh.UprightForceProofExclusion
public import TetrominoDeposition.Sh.UprightForceProofWider
public import TetrominoDeposition.Shells.ForceProof

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

def LossLower (S : Scales) (v : ℝ) : Prop :=
  ∀ A H : ℝ, 0 < A → 0 < H → ∃ p t₁ : ℝ, 0 < p ∧ S.t₀ ≤ t₁ ∧
    ∀ t : ℝ, t₁ ≤ t → ∀ (e : Time) (a b : Layer), panel e 1 t a b → ∀ z : ℝ,
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        p ≤ P.real {ω | boxLoss v (H*S.B t) a b (siteWindow z (A*S.W t)) univ (N ω)}

theorem loss_lower {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u})
    (h : Dual.Standing S g) (hc : SlabCosts.{u} S g) (hw : Wide.{u} S (g 0))
    (assoc : AssociatedClocks.{u}) (box : BoxLaws.{u}) : LossLower.{u} S (g 0) := by
  intro A H hA hH
  have hS := h.physical
  obtain ⟨δ,t₁,hδ,ht₁,hwide⟩ := hw
  obtain ⟨m,hm,hmH⟩ := ForceProof.pieces_enough (b := S.b) (L := H*S.R)
    (by linarith [hS.b_lt]) hδ
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨D,hD,he⟩ := exclusion paths h hc hA H
  let ρ := S.R*(m:ℝ)^S.b
  have hρ : 1 ≤ ρ := one_le_mul_of_one_le_of_one_le hS.R_ge
    (Real.one_le_rpow hm1 (hS.a_pos.trans hS.ab).le)
  let D' := D*ρ^2
  obtain ⟨p,hp,hprob⟩ := hwide D' (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hρ))
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  have ht₁' := hS.t₀_pos.trans_le ht₁
  refine ⟨1/2*p^m,max T (m*t₁),by positivity,
    ht₁.trans ((le_mul_of_one_le_left ht₁'.le hm1).trans (le_max_right _ _)),?_⟩
  intro t ht e a b hab z Ω _ P _ N hn
  let s := t/m
  have hms : (m:ℝ)*s = t := mul_div_cancel₀ t hm0.ne'
  have hs : t₁ ≤ s := (le_div_iff₀' hm0).mpr ((le_max_right _ _).trans ht)
  have hsp := ht₁'.trans_le hs
  have hst : s ≤ t := by rw [← hms]; exact le_mul_of_one_le_left hsp.le hm1
  have htp := hsp.trans_le hst
  have hb := hS.pos s hsp
  have hratio : S.B t ≤ ρ * S.B s := by
    have h₁ := (hS.ratios s t (ht₁.trans hs) hst).2.1
    rw [show t/s = m by rw [← hms]; field_simp] at h₁
    exact (div_le_iff₀ hb).mp h₁
  have hprice : H*S.B t < m*(δ*S.B s) := by
    calc H*S.B t ≤ H*(ρ*S.B s) := by gcongr
      _ = H*S.R*(m:ℝ)^S.b*S.B s := by unfold ρ; ring
      _ < δ*m*S.B s := mul_lt_mul_of_pos_right hmH hb
      _ = _ := by ring
  have hwidth : D*S.W t ≤ D'*S.W s := by
    have h₁ : S.W t ≤ ρ^2*S.W s := by
      change S.B t ^ 2 ≤ ρ^2 * S.B s ^ 2
      rw [← mul_pow]
      exact pow_le_pow_left₀ (hS.pos t htp).le hratio 2
    unfold D'
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans hD)
  let x := -((e:ℝ)+t)
  have hxt : x+t ≤ 0 := by unfold x; linarith [NNReal.coe_nonneg e]
  rw [same_loss hn hab htp]
  refine combine assoc box hn htp hsp hxt hms hprice hp
    (hT t ((le_max_left _ _).trans ht) e z Ω P N hn) ?_
  intro j
  have hpanel := subpanel hsp (by rwa [hms] : x+m*s ≤ 0) j
  refine (hprob s hs _ _ _ hpanel ⌊z⌋ Ω P N hn).trans (measureReal_mono ?_)
  exact fun ω hω q hq hi => hω q hq (le_trans hi hwidth)

end TetrominoDeposition.Sh.Upright.Forcing
