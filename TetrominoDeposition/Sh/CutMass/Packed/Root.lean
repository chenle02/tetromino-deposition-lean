/- Le Chen. A4. Convert the integer moment of the measurable count to the required real norm. The exact candidate agrees almost surely. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Orders
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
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

def root (B : ℝ≥0∞) (p : ℕ) := 1 + B.toReal ^ (1/(p:ℝ))

lemma root_pos (B : ℝ≥0∞) (p : ℕ) : 0 < root B p := by
  unfold root
  positivity

variable {B : ℝ≥0∞} {G : Point → Set Counts}

omit [IsProbabilityMeasure P] in
lemma root_bound (hp : 1 ≤ p) (hB : B < ∞) {X : Ω → ℝ}
    (hx : AEStronglyMeasurable X P)
    (h : (∫⁻ ω, ‖X ω‖ₑ ^ p ∂P) ≤ B) : Bound P X p (root B p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he := (ENNReal.ofReal_pos.mpr hp').ne'
  have ht : ENNReal.ofReal (p:ℝ) ≠ ∞ := ENNReal.ofReal_ne_top
  have hi : (∫⁻ ω, ‖X ω‖ₑ ^ (ENNReal.ofReal p).toReal ∂P) ≤ B := by
    simp only [ENNReal.toReal_ofReal hp'.le,ENNReal.rpow_natCast]
    exact h
  refine ⟨(memLp_iff_lintegral_rpow_eNorm_lt_top he ht hx).mpr (hi.trans_lt hB),?_⟩
  rw [← toReal_eLpNorm,eLpNorm_eq_lintegral_rpow_eNorm_toReal he ht hx,← ENNReal.toReal_rpow]
  have hh := Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hB.ne hi)
    (show 0 ≤ 1/(ENNReal.ofReal (p:ℝ)).toReal by positivity)
  refine hh.trans ?_
  rw [ENNReal.toReal_ofReal hp'.le]
  exact le_add_of_nonneg_left zero_le_one

lemma to_bound (hn : Clocks P N) (hp : 1 ≤ p) (hB : B < ∞) (hr : 0 < r)
    (ho : Order S d v K r ξ P N p B G)
    (hi₀ : ∀ z ∈ F, Inside d r z) (hf : Spaced S r F) :
    Bound P (fun ω => ((F.filter fun z =>
      Candidate S d (N ω) v K r z ∧ clip d.T z r (S.W r) (N ω) ∈ G z).card : ℝ)) p (root B p) := by
  let E := marked S d v K r G
  let X := fun ω => ((F.filter fun z =>
    Candidate S d (N ω) v K r z ∧ clip d.T z r (S.W r) (N ω) ∈ G z).card : ℝ)
  have hh : ∀ᵐ ω ∂P, X ω = (mass F E (N ω)).toReal ∧ ‖X ω‖ₑ = mass F E (N ω) := by
    filter_upwards [Cell.search_event hn] with ω hω
    have he : X ω = ((F.filter fun z => N ω ∈ E z).card : ℝ) := by
      have ht : (F.filter fun z => N ω ∈ E z) = F.filter fun z =>
          Candidate S d (N ω) v K r z ∧ clip d.T z r (S.W r) (N ω) ∈ G z := by
        refine Finset.filter_congr fun z hz => ?_
        exact and_congr (passes_iff hω.1 hr (hi₀ z hz)) Iff.rfl
      rw [ht]
    rw [he,mass_eq,← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _)]
    simp
  have ha : AEStronglyMeasurable X P :=
    (((mass_meas F (marked_meas S d v K r ho.1)).comp hn.1).ennreal_toReal).aestronglyMeasurable.congr
      (hh.mono fun _ h => h.1.symm)
  refine root_bound hp hB ha (le_trans ?_ (ho.2.2 F hi₀ hf))
  exact (lintegral_congr_ae (hh.mono fun _ h => congrArg (· ^ p) h.2)).le

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
