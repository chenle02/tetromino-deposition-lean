/-
Le Chen. Square IV.2. Count failed dyadic radii before passing to the original pair of clocks.
Book, Chapter 20. The finite product bound is Exchange.BandCount from the one-cell proof. It
only uses the tail at a single radius and independence over bands.
-/
module

public import TetrominoDeposition.Exchange.OptionsBandCount

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.AnchorShell

open Shells.Variables Exchange.BandCount

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {V : Band → ℕ → Ω → ℝ} {r Z A : ℝ}

/-- Charge a failed radius to every shell witnessing failure. At each
sample a finite set of shells already covers all failures. -/
lemma band_moment (hV : ∀ I j, Measurable (V I j))
    (hi : iIndepFun (fun I z j => V I j z) P)
    (hA : 0 ≤ A) (R : Finset ℕ)
    (hb : ∀ I, (∫ z, factor R r Z A I (fun j => V I j z) ∂P) ≤ Real.exp (perBand R I)) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (A *
        ((R.filter fun j => ∃ I, allowance r Z I j < V I j z).card : ℝ))) ∂P) ≤
      ENNReal.ofReal (Real.exp R.card) := by
  let f := fun (F : Finset Band) (z : Ω) =>
    ENNReal.ofReal (Real.exp (A * (charges V r Z R F z : ℝ)))
  have mono : Monotone f := by
    intro F G h z
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (charges_mono r Z R z h)) hA))
  have hm (F : Finset Band) : AEMeasurable (f F) P :=
    (moment_integrable (P := P) (r := r) (Z := Z) hV hA R F).aemeasurable.ennreal_ofReal
  refine le_trans (b := ∫⁻ z, ⨆ F, f F z ∂P) (lintegral_mono fun z => ?_) ?_
  · obtain ⟨F,hF⟩ := count_charges (V := V) r Z R z
    exact le_iSup_of_le F (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hF) hA)))
  · rw [lintegral_iSup_directed hm (fun F G =>
      ⟨F ∪ G,mono Finset.subset_union_left,mono Finset.subset_union_right⟩)]
    refine iSup_le fun F => ?_
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal
      (moment_integrable (P := P) (r := r) (Z := Z) hV hA R F)
      (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (moment_bound hV hi hb F)

/-- The allowance is chosen before the number of radii, the probability
space, and the family of measurements on each shell. -/
theorem exponential_failures.{u} {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hr : 0 < r) (hA : 0 < A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ Z, Z₀ ≤ Z →
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (V : Band → ℕ → Ω → ℝ), (∀ I j, Measurable (V I j)) →
        iIndepFun (fun I z j => V I j z) P →
        (∀ I j y, 1 ≤ y → P.real {z | y < V I j z} ≤ C * Real.exp (-c*y)) →
        ∀ R : Finset ℕ,
          (∫⁻ z, ENNReal.ofReal (Real.exp (A *
            ((R.filter fun j => ∃ I, allowance r Z I j < V I j z).card : ℝ))) ∂P) ≤
            ENNReal.ofReal (Real.exp R.card) := by
  obtain ⟨Z₀,hZ₀,hm⟩ := factor_mean.{u} hC hc hr hA.le
  refine ⟨Z₀,hZ₀,?_⟩
  intro Z hZ Ω _ P _ V hV hi ht R
  exact band_moment hV hi hA.le R (hm Ω P V hV ht Z hZ R)

end TetrominoDeposition.Sh.AnchorShell
