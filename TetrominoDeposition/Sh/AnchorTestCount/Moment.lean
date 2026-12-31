/- Le Chen. Square A4. Summing against an arbitrary measure. No finiteness of the exterior
weight. Adapted from Sh/CutMass/Packed/Mass.lean. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Closure
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Addition (clip)
open Shells.Variables (radius)
open scoped ENNReal NNReal
open ProbabilityTheory

variable {n m : Counts} {T : Time} {d : Data} {z w : Point} {v K D W b h L r ξ : ℝ}
  {S : Scales} {F : Finset Point} {p : ℕ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : Ω → Counts}

open Shells.Count (sum_indicators sum_output sumBound)

variable {E E' O : Point → Set Counts} {B A : ℝ≥0∞} {M : ℕ}

def Moment (P : Measure Ω) (N : Ω → Counts) (E : Point → Set Counts)
    (F : Finset Point) (p : ℕ) (B : ℝ≥0∞) :=
  (∫⁻ ω, mass F E (N ω)^p ∂P) ≤ B * P univ

lemma momentStep (hn : Measurable N) (he : ∀ z, MeasurableSet (E z))
    (he' : ∀ z, MeasurableSet (E' z)) (ho : ∀ z, MeasurableSet (O z))
    (hm : ∀ᵐ ω ∂P, mass F O (N ω) ≤ M) (hprev : Moment P N E' F p B)
    (hcomp : ∀ z ∈ F, (∫⁻ ω, charge F E p 0 (E z) (N ω) ∂P) ≤
      A * ∫⁻ ω, charge F E' p M (O z) (N ω) ∂P) :
    Moment P N E F (p+1) (sumBound p B A M) := by
  have h₁ := sum_indicators P MeasurableSet.univ (fun i : F => N ⁻¹' E i)
    (fun i => (he i).preimage hn) (((mass_meas F he).comp hn).pow_const p)
  have h₂ := sum_output (ρ := P) (H := univ) (M := M) (K := B) (p := p)
    MeasurableSet.univ (fun i : F => N ⁻¹' O i) (fun i => (ho i).preimage hn)
    ((mass_meas F he').comp hn) (by simpa only [mass,Set.indicator,mem_preimage] using hm)
    (by simpa only [Moment,Function.comp_apply,Measure.restrict_univ] using hprev)
  simp only [univ_inter,Measure.restrict_univ,Function.comp_apply,
    mass,Set.indicator,mem_preimage] at h₁ h₂
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset F)) =>
    hcomp i i.property)
  simp only [charge,mass,Set.indicator,Nat.cast_zero,add_zero] at h
  rw [← Finset.mul_sum] at h
  unfold Moment mass
  simp only [Set.indicator,pow_succ']
  rw [← h₁]
  rw [sumBound,mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left h₂ bot_le)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
