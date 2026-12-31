/-
Le Chen. T:sh-order, I12a. Finiteness and conversion to real iterated integrals. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsProofCuts

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Integrals

open Graphical (Time Counts Clocks)
open Bar

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Measure Exchange.Cut} [SFinite ν]

/-- The nonnegative integral is computed on a measurable reader. A
version agreeing almost everywhere gives the same real integral. -/
lemma real_mass {F G : Exchange.Cut → Ω → ℝ} {q : ℝ≥0∞}
    (hm : Measurable (Function.uncurry F)) (hn : ∀ o ω, 0 ≤ F o ω)
    (he : (Function.uncurry F) =ᵐ[ν.prod P] Function.uncurry G)
    (ht : ∫⁻ o, ∫⁻ ω, ENNReal.ofReal (F o ω) ∂P ∂ν = q) (hq : q ≠ ⊤) :
    Integrable (Function.uncurry G) (ν.prod P) ∧ ∫ o, ∫ ω, G o ω ∂P ∂ν = q.toReal := by
  have hp : 0 ≤ᵐ[ν.prod P] Function.uncurry F := .of_forall fun x => hn x.1 x.2
  have hi : (∫⁻ x, ENNReal.ofReal (Function.uncurry F x) ∂ν.prod P) = q :=
    (lintegral_prod _ (ENNReal.measurable_ofReal.comp hm).aemeasurable).trans ht
  have hf : Integrable (Function.uncurry F) (ν.prod P) :=
    ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr (hi.trans_lt hq.lt_top)⟩
  have hg := hf.congr he
  refine ⟨hg,(integral_prod _ hg).symm.trans ?_⟩
  rw [← integral_congr_ae he,integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable,hi]

omit [IsProbabilityMeasure P] [SFinite ν] in
/-- Replacing an exceptional set of clocks at every cut preserves the
product law. -/
lemma agree_clocks {F G : Exchange.Cut → Ω → ℝ}
    (he : ∀ᵐ ω ∂P, ∀ o, F o ω = G o ω) :
    (Function.uncurry F) =ᵐ[ν.prod P] Function.uncurry G :=
  (Measure.quasiMeasurePreserving_snd.ae he).mono fun x hx => hx x.1

/-- Express any positive horizon in the sample reader's coordinates.
Only the exact value at n = 2 is used. -/
lemma horizon {H : Time} (hH : 0 < H) : ∃ ζ : ℝ, ((2 : ℕ) : ℝ) ^ (1 + ζ) = H := by
  refine ⟨Real.log H / Real.log 2 - 1,?_⟩
  rw [add_sub_cancel,Nat.cast_ofNat,Real.rpow_def_of_pos two_pos,
    mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne',Real.exp_log (NNReal.coe_pos.mpr hH)]

end TetrominoDeposition.Sh.Upright.Integrals
