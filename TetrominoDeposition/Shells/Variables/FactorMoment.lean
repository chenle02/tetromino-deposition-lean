/-
Le Chen. The exponential moment charged to a single shell. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.Farthest
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Variables

open Cell (Copies)

variable {M : Measure Copies} {U : Readers} {B : ℝ → ℝ}
  {ρ Z D A : ℝ}

lemma vector_meas (hl : LocalTests B M U) (hD : 1 ≤ D) (I : Band) :
    Measurable (vector U D I) := Measurable.of_eval (hl.read D hD I)

lemma factor_ceiling (R : Finset ℕ) (hA : 0 ≤ A) (I : Band) (x : ℕ → ℝ) :
    factor R ρ Z A I x ≤ Real.exp (A * R.card) := by
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hA
  exact Nat.cast_le.mpr (Finset.card_filter_le _ _)

variable [IsProbabilityMeasure M]

lemma factor_integrable (R : Finset ℕ) (hl : LocalTests B M U)
    (hD : 1 ≤ D) (hA : 0 ≤ A) (I : Band) :
    Integrable (fun z => factor R ρ Z A I (vector U D I z)) M := by
  refine Integrable.of_bound ((measurable_factor R ρ Z A I).comp
    (vector_meas hl hD I)).aestronglyMeasurable (Real.exp (A*R.card)) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (show 0 ≤ factor R ρ Z A I (vector U D I z) from
    (Real.exp_pos _).le)]
  exact factor_ceiling R hA I _

def perBand (R : Finset ℕ) (I : Band) := ∑ j ∈ R, decay I j / 16

lemma factor_mean (hl : LocalTests B M U) (he : Exponential M U)
    (hρ : 0 < ρ) (hA : 0 ≤ A) :
    ∃ Z₀ : ℝ, 1 ≤ Z₀ ∧ ∀ Z, Z₀ ≤ Z → ∀ D, 1 ≤ D → ∀ (R : Finset ℕ) I,
      (∫ z, factor R ρ Z A I (vector U D I z) ∂M) ≤ Real.exp (perBand R I) := by
  obtain ⟨C,c,hC,hc,ht⟩ := he
  obtain ⟨Z₀,h₀,hbudget⟩ := tail_budget hC hc hρ A
  refine ⟨Z₀,h₀,?_⟩
  intro Z hZ D hD R I
  let g := fun j => (test U ρ Z D I j)ᶜ.indicator (fun _ => weight A I j)
  have hm (j) : MeasurableSet (test U ρ Z D I j)ᶜ :=
    ((hl.split D hD ρ Z 1 j).1 I).compl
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
  exact (mul_le_mul_of_nonneg_right (failure_tail ht hD I j ha)
    (show 0 ≤ weight A I j from (Real.exp_pos _).le)).trans (hbudget Z hZ I j)

end TetrominoDeposition.Shells.Variables
