/- Le Chen. A4. Sum the one-centre inequalities with a simultaneous multiplicity bound. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Strips
public import TetrominoDeposition.Shells.Count.SumOutput
public import TetrominoDeposition.Shells.Count.LawFiber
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
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}

open Shells.Count (sum_indicators sum_output sumBound)

def mass (F : Finset Point) (E : Point → Set Counts) (n : Counts) : ℝ≥0∞ :=
  ∑ z : F, (E z).indicator (fun _ => (1:ℝ≥0∞)) n

variable {E E' O : Point → Set Counts} {B A : ℝ≥0∞} {M : ℕ}

lemma mass_eq (F : Finset Point) (E : Point → Set Counts) (n : Counts) :
    mass F E n = ((F.filter (fun z => n ∈ E z)).card : ℝ≥0∞) := by
  rw [mass,Finset.sum_coe_sort F (fun z => (E z).indicator (fun _ => (1:ℝ≥0∞)) n)]
  simp only [Set.indicator,Finset.sum_boole]

lemma mass_meas (F : Finset Point) (he : ∀ z, MeasurableSet (E z)) :
    Measurable (mass F E) :=
  Finset.measurable_fun_sum _ fun i _ => measurable_const.indicator (he i)

def Raised (P : Measure Ω) (N : Ω → Counts) (E : Point → Set Counts)
    (F : Finset Point) (p : ℕ) (B : ℝ≥0∞) :=
  (∫⁻ ω, mass F E (N ω)^p ∂P) ≤ B

def charge (F : Finset Point) (E : Point → Set Counts) (p M : ℕ) (U : Set Counts) :=
  U.indicator (fun n => (mass F E n + M)^p)

lemma charge_meas (F : Finset Point) (he : ∀ z, MeasurableSet (E z))
    (p M : ℕ) {U : Set Counts} (hU : MeasurableSet U) : Measurable (charge F E p M U) :=
  (((mass_meas F he).add_const _).pow_const _).indicator hU

lemma mass_step (hn : Measurable N) (he : ∀ z, MeasurableSet (E z))
    (he' : ∀ z, MeasurableSet (E' z)) (ho : ∀ z, MeasurableSet (O z))
    (hm : ∀ᵐ ω ∂P, mass F O (N ω) ≤ M) (hprev : Raised P N E' F p B)
    (hcomp : ∀ z ∈ F, (∫⁻ ω, charge F E p 0 (E z) (N ω) ∂P) ≤
      A * ∫⁻ ω, charge F E' p M (O z) (N ω) ∂P) :
    Raised P N E F (p+1) (sumBound p B A M) := by
  have h₁ := sum_indicators P MeasurableSet.univ (fun i : F => N ⁻¹' E i)
    (fun i => (he i).preimage hn) (((mass_meas F he).comp hn).pow_const p)
  have h₂ := sum_output (ρ := P) (H := univ) (M := M) (K := B) (p := p)
    MeasurableSet.univ (fun i : F => N ⁻¹' O i) (fun i => (ho i).preimage hn)
    ((mass_meas F he').comp hn) (by simpa only [mass,Set.indicator,mem_preimage] using hm)
    (by simpa only [Raised,Function.comp_apply,Measure.restrict_univ,measure_univ,mul_one] using hprev)
  simp only [univ_inter,Measure.restrict_univ,measure_univ,mul_one,Function.comp_apply,
    mass,Set.indicator,mem_preimage] at h₁ h₂
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset F)) =>
    hcomp i i.property)
  simp only [charge,mass,Set.indicator,Nat.cast_zero,add_zero] at h
  rw [← Finset.mul_sum] at h
  unfold Raised mass
  simp only [Set.indicator,pow_succ']
  rw [← h₁]
  exact h.trans (mul_le_mul_of_nonneg_left h₂ bot_le)

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
