/-
Le Chen. A stationary profile evaluated at an independent integrable site. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapSetup
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Ages.Diagram.GapSetup

open Graphical

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {ν : Measure (Profile ℝ)} {cap : ℝ} {Z : Ω → ℤ}

lemma pin_integral (G : X.GapSetup ν cap) (hm : Measurable Z)
    (hi : Integrable (fun ω => |(Z ω:ℝ)|) X.law) :
    Integrable (fun z : Profile ℝ × Ω => z.1 (Z z.2)) (ν.prod X.law) ∧
    (∫ z : Profile ℝ × Ω, z.1 (Z z.2) ∂ν.prod X.law) = 0 := by
  have hν := G.limit.1
  have he : Measurable (fun p : Profile ℝ × ℤ => p.1 p.2) :=
    measurable_from_prod_countable_left fun i => measurable_pi_apply i
  have hf : Measurable (fun z : Profile ℝ × Ω => z.1 (Z z.2)) :=
    he.comp (measurable_fst.prodMk (hm.comp measurable_snd))
  have hu : Measurable (fun ω => ∫ P, ‖P (Z ω)‖ ∂ν) :=
    (measurable_of_countable (fun i : ℤ => ∫ P, ‖P i‖ ∂ν)).comp hm
  have hs : Integrable (fun ω => G.D*(X.envelope 0 (1/8) 1 +
      |(Z ω:ℝ)| * X.slope 0 (1/8) cap 1)) X.law :=
    ((integrable_const _).add (hi.mul_const _)).const_mul _
  have hj : Integrable (fun z : Profile ℝ × Ω => z.1 (Z z.2)) (ν.prod X.law) := by
    refine (integrable_prod_iff' hf.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun ω => (G.inv.1 (Z ω)).1,hs.mono' hu.aestronglyMeasurable ?_⟩
    filter_upwards with ω
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [Real.norm_eq_abs]
    exact ((G.stat.2 ν G.limit).2 1 le_rfl).1 (Z ω)
  refine ⟨hj,?_⟩
  rw [integral_prod_symm _ hj]
  have hz (ω : Ω) : (∫ P, P (Z ω) ∂ν) = 0 := (G.inv.1 _).2.1
  simp only [hz,integral_zero]

lemma pin_pair_integral (G : X.GapSetup ν cap) (hm : Measurable Z)
    (hi : Integrable (fun ω => |(Z ω:ℝ)|) X.law) :
    let p : Profile ℝ × Ω → ℝ := fun z => z.1 (Z z.2) + z.1 (-(Z z.2))
    Integrable p (ν.prod X.law) ∧ (∫ z, p z ∂ν.prod X.law) = 0 := by
  obtain ⟨h₁,e₁⟩ := G.pin_integral hm hi
  obtain ⟨h₂,e₂⟩ := G.pin_integral (Z := fun ω => -(Z ω)) hm.neg
    (by simpa only [Int.cast_neg,abs_neg] using hi)
  refine ⟨h₁.add h₂,?_⟩
  rw [integral_add h₁ h₂,e₁,e₂,zero_add]

end TetrominoDeposition.Ages.Diagram.GapSetup
