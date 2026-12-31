/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. Band moments using marginal tails. Adapted from
Shells.Variables.FactorMoment, ProductMoment and Excess. No monotonicity across refills is
assumed. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofFilledTail
public import TetrominoDeposition.Shells.Variables.Excess

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.BandLaw

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Shells.Variables
open Cell (Copies AxisZ RecordZ)
variable {M : Measure Copies} {U : Variables.Readers} {B : ℝ → ℝ}
  {ρ Z D A ε d e n : ℝ}

/-- Independence across bands, with unrestricted dependence among radii on one band. -/
structure Tests (M : Measure Copies) (U : Variables.Readers) : Prop where
  read : ∀ D, 1 ≤ D → ∀ I j, Measurable (value U D I j)
  independent : ∀ D, 1 ≤ D → iIndepFun (fun I z j => value U D I j z) M

def Marginal (M : Measure Copies) (U : Variables.Readers) (C c : ℝ) : Prop :=
  ∀ D, 1 ≤ D → ∀ I j ρ Z, 1 ≤ allowance ρ Z I j →
    M.real (test U ρ Z D I j)ᶜ ≤ C * Real.exp (-c * allowance ρ Z I j)

lemma Tests.test_meas (hl : Tests M U) (D : ℝ) (hD : 1 ≤ D) (I : Band) (j : ℕ) :
    MeasurableSet (test U ρ Z D I j) :=
  measurableSet_le (hl.read D hD I j) measurable_const

lemma vector_meas (hl : Tests M U) (hD : 1 ≤ D) (I : Band) :
    Measurable (vector U D I) := Measurable.of_eval (hl.read D hD I)

variable [IsProbabilityMeasure M]

lemma factor_integrable (R : Finset ℕ) (hl : Tests M U)
    (hD : 1 ≤ D) (hA : 0 ≤ A) (I : Band) :
    Integrable (fun z => factor R ρ Z A I (vector U D I z)) M := by
  refine Integrable.of_bound ((measurable_factor R ρ Z A I).comp
    (vector_meas hl hD I)).aestronglyMeasurable (Real.exp (A*R.card)) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (show 0 ≤ factor R ρ Z A I (vector U D I z) from
    (Real.exp_pos _).le)]
  exact factor_ceiling R hA I _

lemma factor_mean (M : Measure Copies) [IsProbabilityMeasure M] {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hρ : 0 < ρ) (hA : 0 ≤ A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ U, Tests M U → Marginal M U C c →
      ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D → ∀ (R : Finset ℕ) I,
      (∫ z, factor R ρ Z A I (vector U D I z) ∂M) ≤ Real.exp (perBand R I) := by
  obtain ⟨Z₀,h₀,hbudget⟩ := tail_budget hC hc hρ A
  refine ⟨Z₀,h₀,?_⟩
  intro U hl ht Z hZ D hD R I
  let g := fun j => (test U ρ Z D I j)ᶜ.indicator (fun _ => weight A I j)
  have hm (j) : MeasurableSet (test U ρ Z D I j)ᶜ :=
    (hl.test_meas D hD I j).compl
  have hi (j) : Integrable (g j) M :=
    (integrable_const _).indicator (hm j)
  have hs := integrable_finsetSum R (fun j _ => hi j)
  have hu := integral_mono (factor_integrable (ρ := ρ) (Z := Z) R hl hD hA I)
    ((integrable_const (1:ℝ)).add hs) (factor_bound R ρ Z D A hA I U)
  apply hu.trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hs, integral_const,
    integral_finsetSum _ (fun j _ => hi j)]
  simp only [probReal_univ, one_smul]
  rw [add_comm]
  refine le_trans (add_le_add ?_ (le_refl _)) (Real.add_one_le_exp _)
  apply Finset.sum_le_sum
  intro j _
  have ha := allowance_lower hρ (h₀.trans hZ) I j
  unfold g
  rw [integral_indicator_const _ (hm j), smul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (ht D hD I j ρ Z ha)
    (show 0 ≤ weight A I j from (Real.exp_pos _).le)).trans (hbudget Z hZ I j)
lemma moment_integrable (hl : Tests M U) (hD : 1 ≤ D)
    (hA : 0 ≤ A) (R : Finset ℕ) (F : Finset Band) :
    Integrable (moment U D ρ Z A R F) M := by
  have hm : Measurable (moment U D ρ Z A R F) := by
    simp_rw [funext (moment_eq (U := U) (D := D) (ρ := ρ) (Z := Z) (A := A) R F)]
    exact Finset.measurable_fun_prod F fun i _ =>
      (measurable_factor _ _ _ _ i).comp (vector_meas hl hD i)
  refine Integrable.of_bound hm.aestronglyMeasurable (∏ _i ∈ F, Real.exp (A * R.card)) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (show 0 ≤ moment U D ρ Z A R F z from (Real.exp_pos _).le),
    moment_eq]
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    (fun i _ => factor_ceiling R hA i _)

lemma moment_bound (M : Measure Copies) [IsProbabilityMeasure M] {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hρ : 0 < ρ) (hA : 0 ≤ A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ U, Tests M U → Marginal M U C c →
      ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D →
      ∀ (R : Finset ℕ) (F : Finset Band),
        (∫ z, moment U D ρ Z A R F z ∂M) ≤ Real.exp R.card := by
  obtain ⟨Z₀,hz,hb⟩ := factor_mean M hC hc hρ hA
  refine ⟨Z₀,hz,?_⟩
  intro U hl ht Z hZ D hD R F
  have hi := (hl.independent D hD).precomp (Subtype.val_injective (p := (· ∈ F)))
  have hx := hi.integral_fun_prod_comp (X := fun I : F => vector U D I.val)
    (f := fun I : F => factor R ρ Z A I.val)
    (fun I => (vector_meas hl hD I).aemeasurable)
    (fun I => (measurable_factor R ρ Z A I).aestronglyMeasurable)
  let g := fun I z => factor R ρ Z A I (vector U D I z)
  have hs (z) : moment U D ρ Z A R F z = ∏ i : F, g i.val z :=
    (moment_eq R F z).trans (Finset.prod_coe_sort F (fun i => g i z)).symm
  simp_rw [hs]
  refine le_trans hx.le ?_
  refine le_trans (Finset.prod_coe_sort F (fun i => ∫ z, g i z ∂M)).le ?_
  apply le_trans _ (Real.exp_le_exp.mpr (sum_perBand R F))
  rw [Real.exp_sum]
  refine Finset.prod_le_prod₀ ?_ (fun i _ => hb U hl ht Z hZ D hD R i)
  exact fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le
lemma overflow_bound (hl : Tests M U) (hD : 1 ≤ D) (hA : 0 ≤ A)
    (R : Finset ℕ) (F : Finset Band)
    (h : (∫ z, moment U D ρ Z A R F z ∂M) ≤ Real.exp R.card) :
    M.real (overflow U D ρ Z ε R F) ≤ Real.exp ((1-A*ε)*R.card) := by
  let b := Real.exp (A*(ε*R.card))
  have ht := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall
    (fun _ => (Real.exp_pos _).le)) (moment_integrable hl hD hA R F (ρ := ρ) (Z := Z)) b
  have hs : overflow U D ρ Z ε R F ⊆ {x | b ≤ moment U D ρ Z A R F x} :=
    fun _ hz => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hz) hA)
  apply (measureReal_mono hs).trans
  rw [show (1-A*ε)*R.card = R.card - A*(ε*R.card) by ring, Real.exp_sub,
    le_div_iff₀ (Real.exp_pos _), mul_comm]
  exact ht.trans h

lemma excess_bound (M : Measure Copies) [IsProbabilityMeasure M] {C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hρ : 0 < ρ) (hA : 0 ≤ A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ U, Tests M U → Marginal M U C c →
      ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D → ∀ d e n ε,
      M.real (excess U ρ Z D d e n ε) ≤ Real.exp ((1-A*ε)*(indices d e n).card) := by
  obtain ⟨Z₀,h₀,hb⟩ := moment_bound M hC hc hρ hA
  refine ⟨Z₀,h₀,?_⟩
  intro U hl ht Z hZ D hD d e n ε
  apply (measureReal_mono excess_subset).trans
  apply ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
  rw [(overflow_mono (U := U) (D := D) (ρ := ρ) (Z := Z) (ε := ε)
    (indices d e n)).directed_le.measure_iUnion]
  apply iSup_le
  intro F
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr
    (overflow_bound hl hD hA _ F (hb U hl ht Z hZ D hD _ F))

end TetrominoDeposition.Sh.Upright.Refill.BandLaw
