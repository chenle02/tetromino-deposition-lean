/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Flat spatial moments on
the physical clock line, uniform in the origin.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofWindows
public import TetrominoDeposition.Cell.ScoreReader
public import TetrominoDeposition.Cell.SpatialOscillationTarget
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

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

lemma lp_four {p C r : ℝ} (hp : 0 < p) (hC : 0 < C) (hr : 0 ≤ r) {X Y : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal p) P) (hx : lpNorm X (ENNReal.ofReal p) P ≤ C*r)
    (he : Y =ᵐ[P] (4:ℝ) • X) : Endgame.Moment P Y p ((4*C)^p) r := by
  have h₀ := (ENNReal.ofReal_pos.mpr hp).ne'
  have hy := (hX.const_smul (4:ℝ)).ae_eq he.symm
  have hY : lpNorm Y (ENNReal.ofReal p) P ≤ (4*C)*r := by
    have h : lpNorm Y (ENNReal.ofReal p) P = lpNorm ((4:ℝ) • X) (ENNReal.ofReal p) P := by
      rw [lpNorm,lpNorm,eLpNorm_congr_ae he]
    rw [h,lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [hx]
  refine ⟨hy.aestronglyMeasurable.aemeasurable,?_,?_⟩
  · simpa only [ENNReal.toReal_ofReal hp.le,Real.norm_eq_abs] using
      (integrable_norm_rpow_iff hy.aestronglyMeasurable h₀ ENNReal.ofReal_ne_top).2 hy
  · rw [lpNorm_eq_integral_norm_rpow_toReal h₀ ENNReal.ofReal_ne_top
      hy.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le] at hY
    simp only [Real.norm_eq_abs] at hY
    have h₁ : 0 ≤ ∫ ω, |Y ω|^p ∂P := integral_nonneg fun _ => by positivity
    have h₂ := Real.rpow_le_rpow (Real.rpow_nonneg h₁ p⁻¹) hY hp.le
    rwa [← Real.rpow_mul h₁,inv_mul_cancel₀ hp.ne',Real.rpow_one,
      Real.mul_rpow (by positivity : 0 ≤ 4*C) hr] at h₂

def Spatial : Prop :=
  ∃ K : ℕ → ℝ, ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts), Clocks P N → ∀ t : Time, 1 ≤ (t:ℝ) →
      Cell.SpatialMoments P (fun ω i => Cell.scoreFromZero N (fun _ => M) .output 0 i t ω) K

lemma spatial (h : FlatMoments.{u}) : Spatial.{u} := by
  choose C hC htest using fun p : ℕ => h (max 1 (p:ℝ)) (le_max_left _ _)
  refine ⟨fun p => (4*C p)^(p:ℝ),?_⟩
  intro Ω _ P _ N hn t ht p hp y m hm
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hd := shifted hn y
  have h₁ := htest p Ω P _ hd t (one_pos.trans_le ht) m hm
  rw [max_eq_right hp'] at h₁
  refine lp_four (one_pos.trans_le hp') (hC p) (Real.sqrt_nonneg _) h₁.1 h₁.2 ?_
  filter_upwards [Cell.search_event hn,Cell.search_event hd,four hd t m,four hd t 0]
    with ω hx hy h₁ h₂
  have he := Cell.scores_shift hx.1 hx.2 M y
  rw [Cell.scores_eq hy.1 hy.2] at he
  have e (i : ℤ) : Cell.scoreFromZero (fun w => shift y (N w)) (fun _ => M) .output 0 i t ω =
      Cell.scoreFromZero N (fun _ => M) .output 0 (i+y) t ω :=
    congrArg Prod.fst (congrFun (congrFun (congrFun (congrFun he i) (Cell.initialWindow t)) .output) 0)
  rw [e] at h₁
  rw [e,zero_add] at h₂
  simp only [Pi.smul_apply,smul_eq_mul,add_comm y (m:ℤ),h₁,h₂,mul_sub]

end TetrominoDeposition.Sh.Upright.Ratios
