/-
Le Chen. The Koopman operator of a measure-preserving map σ on L²(μ). Its iterates act by
composition with the iterates of σ, so its Birkhoff averages are, almost everywhere, the
Birkhoff averages of the function. They converge in L² (Mathlib
`tendsto_birkhoffAverage_orthogonalProjection`). Book, Chapter 14 (I5).
-/
module

public import Mathlib.Analysis.InnerProductSpace.MeanErgodic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Dynamics.BirkhoffSum.Integrable
public import Mathlib.Dynamics.BirkhoffSum.Average

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology ENNReal

namespace TetrominoDeposition.Speed

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {σ : α → α}

/-- The Koopman operator of a measure-preserving map on L²(μ). -/
def koopman (hσ : MeasurePreserving σ μ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (Lp.compMeasurePreservingₗᵢ ℝ σ hσ).toContinuousLinearMap

lemma koopman_norm (hσ : MeasurePreserving σ μ μ) : ‖koopman hσ‖ ≤ 1 :=
  LinearIsometry.norm_toContinuousLinearMap_le _

lemma koopman_apply (hσ : MeasurePreserving σ μ μ) (g : Lp ℝ 2 μ) :
    (koopman hσ g : α → ℝ) =ᵐ[μ] g ∘ σ :=
  Lp.coeFn_compMeasurePreserving g hσ

lemma koopman_iterate (hσ : MeasurePreserving σ μ μ) (g : Lp ℝ 2 μ) (k : ℕ) :
    (((koopman hσ)^[k] g : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] g ∘ σ^[k] := by
  induction k with
  | zero => exact Eventually.of_forall fun x => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ]
    exact (koopman_apply hσ _).trans (hσ.quasiMeasurePreserving.ae_eq_comp ih)

lemma koopman_birkhoffSum (hσ : MeasurePreserving σ μ μ) (g : Lp ℝ 2 μ) (n : ℕ) :
    ((birkhoffSum (koopman hσ) id n g : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] birkhoffSum σ g n := by
  induction n with
  | zero =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [birkhoffSum_zero_apply, hx, birkhoffSum_zero]
  | succ n ih =>
    rw [birkhoffSum_succ_apply, id_eq]
    filter_upwards [Lp.coeFn_add (birkhoffSum (koopman hσ) id n g) ((koopman hσ)^[n] g), ih,
      koopman_iterate hσ g n] with x h1 h2 h3
    rw [h1, Pi.add_apply, h2, birkhoffSum_succ_apply, h3]
    rfl

lemma koopman_birkhoffAverage (hσ : MeasurePreserving σ μ μ) (g : Lp ℝ 2 μ) (n : ℕ) :
    ((birkhoffAverage ℝ (koopman hσ) id n g : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] birkhoffAverage ℝ σ g n := by
  filter_upwards [Lp.coeFn_smul ((n:ℝ)⁻¹) (birkhoffSum (koopman hσ) id n g),
    koopman_birkhoffSum hσ g n] with x h1 h2
  simp only [birkhoffAverage]
  rw [h1, Pi.smul_apply, h2]

/-- The Koopman Birkhoff averages converge in L². -/
lemma koopman_tendsto (hσ : MeasurePreserving σ μ μ) (g : Lp ℝ 2 μ) :
    ∃ L, Tendsto (fun n => birkhoffAverage ℝ (koopman hσ) id n g) atTop (𝓝 L) :=
  ⟨_, (koopman hσ).tendsto_birkhoffAverage_orthogonalProjection (koopman_norm hσ) g⟩

end TetrominoDeposition.Speed
