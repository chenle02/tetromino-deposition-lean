/-
Le Chen. Combining the independent shells on a finite set. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.FactorMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)
open scoped Classical

variable {M : Measure Copies} {U : Readers} {B : ℝ → ℝ}
  {ρ Z D A : ℝ}

def charges (U : Readers) (D ρ Z : ℝ) (R : Finset ℕ) (F : Finset Band) (z : Copies) : ℕ :=
  ∑ I ∈ F, countAt R ρ Z I (vector U D I z)

def moment (U : Readers) (D ρ Z A : ℝ) (R : Finset ℕ) (F : Finset Band) (z : Copies) :=
  Real.exp (A * (charges U D ρ Z R F z : ℝ))

lemma moment_eq (R : Finset ℕ) (F : Finset Band) (z : Copies) :
    moment U D ρ Z A R F z = ∏ I ∈ F, factor R ρ Z A I (vector U D I z) := by
  simp only [moment, charges, Nat.cast_sum, Finset.mul_sum, Real.exp_sum, factor]

lemma sum_perBand (R : Finset ℕ) (F : Finset Band) :
    ∑ I ∈ F, perBand R I ≤ R.card := by
  unfold perBand
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _j ∈ R, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← Finset.sum_div,div_le_iff₀ (by norm_num : (0:ℝ) < 16),one_mul]
      exact sum_decay F j
    _ = _ := by simp

variable [IsProbabilityMeasure M]

lemma moment_integrable (hl : LocalTests B M U) (hD : 1 ≤ D)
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

lemma moment_bound (hl : LocalTests B M U) (he : Exponential M U)
    (hρ : 0 < ρ) (hA : 0 ≤ A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D →
      ∀ (R : Finset ℕ) (F : Finset Band),
        (∫ z, moment U D ρ Z A R F z ∂M) ≤ Real.exp R.card := by
  obtain ⟨Z₀,hz,hb⟩ := factor_mean hl he hρ hA
  refine ⟨Z₀,hz,?_⟩
  intro Z hZ D hD R F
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
  refine Finset.prod_le_prod₀ ?_ (fun i _ => hb Z hZ D hD R i)
  exact fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le

end TetrominoDeposition.Shells.Variables
