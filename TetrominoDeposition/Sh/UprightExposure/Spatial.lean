/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Sh.UprightRatiosProof{Variance,Spatial} to
the field in book units, with targets for upright payments.
-/
module
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

public import TetrominoDeposition.Sh.UprightExposure.Canonical
public import TetrominoDeposition.Sh.PathProof
public import TetrominoDeposition.Cell.ScoreReader
public import TetrominoDeposition.Cell.SpatialOscillationClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Diameter (slab)

open Graphical
open Shells Shells.Variables
open Cell (Bits)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

lemma shifted (hn : Clocks P N) (d : ℤ) : Clocks P (fun ω => shift d (N ω)) := by
  have hf : Measurable (shift d : Counts → Counts) :=
    Measurable.of_eval fun i => measurable_pi_apply (i+d)
  exact ⟨hf.comp hn.1,hn.2.1.mono fun ω hw i => hw (i+d),
    hn.2.2.1.precomp (g := fun i => i+d) (fun _ _ => add_right_cancel),
    fun i => hn.2.2.2.1 (i+d),fun i => hn.2.2.2.2 (i+d)⟩

lemma four {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (t : Time) (j : ℤ) :
    Cell.scoreFromZero N (fun _ => M) .output 0 j t =ᵐ[P] fun ω => 4 * field N t 0 j ω := by
  filter_upwards [Cell.search_event hn] with ω hω
  have h := (barConversion.2 (N ω) hω.1).2.2.2 hω.2 j (Cell.initialWindow t) .output 0
  rw [mul_zero] at h
  simp only [field, Cell.scoreFromZero, h]
  ring

lemma field_shift [IsProbabilityMeasure P] (hn : Clocks P N) (d j : ℤ) (t : Time) :
    field (fun w => shift d (N w)) t 0 j =ᵐ[P] field N t 0 (j+d) := by
  have hd := shifted hn d
  filter_upwards [Cell.search_event hn,Cell.search_event hd,four hd t j,four hn t (j+d)]
    with ω hx hy h₁ h₂
  have he := Cell.scores_shift hx.1 hx.2 M d
  rw [Cell.scores_eq hy.1 hy.2] at he
  have e : Cell.scoreFromZero (fun w => shift d (N w)) (fun _ => M) .output 0 j t ω =
      Cell.scoreFromZero N (fun _ => M) .output 0 (j+d) t ω :=
    congrArg Prod.fst (congrFun (congrFun (congrFun (congrFun he j) (Cell.initialWindow t)) .output) 0)
  rw [e,h₂] at h₁
  exact (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) h₁).symm

lemma lp_bound {p C r : ℝ} (hp : 0 < p) (hC : 0 < C) (hr : 0 ≤ r) {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal p) P) (hx : lpNorm X (ENNReal.ofReal p) P ≤ C*r)
    (he : Y =ᵐ[P] X) : Endgame.Moment P Y p (C^p) r := by
  have h₀ := (ENNReal.ofReal_pos.mpr hp).ne'
  have hy := hX.ae_eq he.symm
  have hY : lpNorm Y (ENNReal.ofReal p) P ≤ C*r := by
    have h : lpNorm Y (ENNReal.ofReal p) P = lpNorm X (ENNReal.ofReal p) P := by
      rw [lpNorm,lpNorm,eLpNorm_congr_ae he]
    exact h.trans_le hx
  refine ⟨hy.aestronglyMeasurable.aemeasurable,?_,?_⟩
  · simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hy.aestronglyMeasurable h₀ ENNReal.ofReal_ne_top).2 hy
  · rw [lpNorm_eq_integral_norm_rpow_toReal h₀ ENNReal.ofReal_ne_top
      hy.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hY
    simp only [Real.norm_eq_abs] at hY
    have h₁ : 0 ≤ ∫ ω, |Y ω|^p ∂P := integral_nonneg fun _ => by positivity
    have h₂ := Real.rpow_le_rpow (Real.rpow_nonneg h₁ p⁻¹) hY hp.le
    rwa [← Real.rpow_mul h₁,inv_mul_cancel₀ hp.ne',Real.rpow_one,
      Real.mul_rpow (by positivity : 0 ≤ C) hr] at h₂

def Spatial : Prop :=
  ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → ∀ t : Time, 1 ≤ (t:ℝ) →
      Cell.SpatialMoments P (fun ω i => field N t 0 i ω) K

lemma spatial (h : FlatMoments.{u}) : Spatial.{u} := by
  choose C hC htest using fun p : ℕ => h (max 1 (p:ℝ)) (le_max_left _ _)
  refine ⟨fun p => (C p)^(p:ℝ),?_⟩
  intro Ω _ P _ N hn t ht p hp y m hm
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hd := shifted hn y
  have h₁ := htest p Ω P _ hd t (one_pos.trans_le ht) m hm
  rw [max_eq_right hp'] at h₁
  refine lp_bound (one_pos.trans_le hp') (hC p) (Real.sqrt_nonneg _) h₁.1 h₁.2 ?_

  filter_upwards [field_shift hn y m t,field_shift hn y 0 t] with ω h₁ h₂
  rw [zero_add] at h₂
  simp only [add_comm y (m:ℤ),h₁,h₂]

end TetrominoDeposition.Sh.Upright.Trace
