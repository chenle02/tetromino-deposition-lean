/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Adapted from Sh.PositiveCuts.Moments (SQ2). Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsProofLaw
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {d : Data} {K : ℝ}

lemma Law.slice (hl : Law P N d) {U : Set Cut} (hu : MeasurableSet U)
    (h : NormBound P (fun ω => d.mass (N ω) U) 1 K) :
    mass P N d (U ×ˢ univ) ≤ ENNReal.ofReal K := by
  obtain ⟨hm,hb⟩ := h
  rw [hl.rect hu MeasurableSet.univ,Measure.restrict_univ]
  rw [ENNReal.ofReal_one, lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hb
  exact ENNReal.ofReal_le_ofReal ((integral_mono_ae
    (hm.integrable (by simp)) (hm.integrable (by simp)).norm
    (ae_of_all _ fun _ => Real.le_norm_self _)).trans hb)

lemma Law.clock (hl : Law P N d) {E : Set Ω} (he : MeasurableSet E)
    (h : NormBound P (fun ω => d.mass (N ω) univ) 2 K) :
    mass P N d (univ ×ˢ E) ≤ ENNReal.ofReal (K * (P.real E)^(1/2 : ℝ)) := by
  let f := fun ω => d.mass (N ω) univ
  let g := E.indicator (fun _ => (1 : ℝ))
  have hg : MemLp g (ENNReal.ofReal 2) P := (memLp_const 1).indicator he.nullMeasurableSet
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two h.1 hg
  have hg' : (fun ω => ‖g ω‖ ^ (2 : ℝ)) = g := by
    ext ω
    by_cases hω : ω ∈ E <;> simp [g,hω]
  have hprod : (fun ω => ‖f ω‖ * ‖g ω‖) = E.indicator (fun ω => ‖f ω‖) := by
    ext ω
    by_cases hω : ω ∈ E <;> simp [g,hω]
  change (∫ ω, ‖f ω‖ * ‖g ω‖ ∂P) ≤ _ at hcs
  rw [hprod,hg',integral_indicator he,show (∫ ω, g ω ∂P) = P.real E by
    simp [g,integral_indicator he]] at hcs
  have hb := h.2
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by finiteness) h.1.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num),← one_div] at hb
  have hi : Integrable f (P.restrict E) := (h.1.integrable (by norm_num)).restrict
  rw [hl.rect MeasurableSet.univ he]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (hcs.trans (mul_le_mul_of_nonneg_right hb
    (by positivity))))
  exact integral_mono hi hi.norm (fun _ => Real.le_norm_self _)

lemma Law.total (hl : Law P N d) (h : NormBound P (fun ω => d.mass (N ω) univ) 2 K) :
    mass P N d univ ≤ ENNReal.ofReal K := by
  simpa using hl.clock MeasurableSet.univ h

end TetrominoDeposition.Sh.Upright.Refill.First
