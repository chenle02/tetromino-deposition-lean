/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionPath
public import TetrominoDeposition.Cell.FreshExtensionBudget
public import TetrominoDeposition.Cell.LiftRamp
public import TetrominoDeposition.Cell.FilmShift

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {f z : Film} {x y j : ℤ} {d s T : Time} {g : ℝ → ℝ}
  {a u ν k X S W R θ A C m q ε η : ℝ}

def read (d T : Time) (u : ℝ) (y : ℤ) (p : Film × Film) :=
  gain u y T (stitch d p)

lemma read_law (hc : MarkedClocks α ρ frames flags) (d T : Time) (u : ℝ) (y : ℤ) :
    IdentDistrib (read d T u y) (gain u 0 T) (ρ.prod ρ) ρ := by
  have h := same_score (cell_inputs hc) .output u T y
  exact (ramp_pull (attach_mp hc d) h.aemeasurable_fst).trans h

lemma read_bound (hc : MarkedClocks α ρ frames flags) (hθ : 0 < θ) (hs : 0 < S)
    (d : Time) (R : ℝ) (y : ℤ → ℤ)
    (hi : Integrable (gain u 0 T) ρ)
    (hf : Integrable (fun f => (gain u 0 T f-m)^4) ρ)
    (hb : (∫ f, (gain u 0 T f-m)^4 ∂ρ) ≤ (C*A⁻¹*S)^4) :
    ∃ V : Film → ℝ, Integrable V ρ ∧
      (∫ f, V f ∂ρ) ≤ budget C R θ * (A⁻¹)^4*S ∧
      ∀ᵐ f ∂ρ, 0 ≤ V f ∧ ∀ i : ℤ,
        Integrable (fun z => gain u (y i) T (attachFilm d f z)) ρ ∧
        ∀ M : ℝ, 0 ≤ M → 1+|(i:ℝ)| ≤ R*(1+M) →
          (∫ z, gain u (y i) T (attachFilm d f z) ∂ρ) ≤ m + θ*S*(1+M) + V f := by
  let F := fun i => read d T u (y i)
  have h₁ : ∀ i, Integrable (F i) (ρ.prod ρ) :=
    fun i => (read_law hc d T u (y i)).integrable_iff.mpr hi
  have h₂ := fun i => (read_law hc d T u (y i)).comp
    (show Measurable (fun x : ℝ => (x-m)^4) by fun_prop)
  obtain ⟨V,hv,hm,hu⟩ := allowance hθ hs R F (m:=m) (C:=C) (A:=A) h₁
    (fun i => (h₂ i).integrable_iff.mpr hf)
    (fun i => (h₂ i).integral_eq.trans_le hb)
  refine ⟨V,hv,hm,?_⟩
  filter_upwards [hu,ae_all_iff.mpr (fun i => (h₁ i).prod_right_ae)] with f h h'
  exact ⟨h.1,fun i => ⟨h' i,h.2 i⟩⟩

end FreshExtension

end TetrominoDeposition.Cell
