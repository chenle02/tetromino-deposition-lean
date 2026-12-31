/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceSites

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

lemma flat_cost (hm : MarkedClocks α P N M) (t : Time) (y : ℤ) :
    let f := fun ω => height (N ω) (M ω) t y 0
    let m := ∫ ω, S N M t 0 ω ∂P
    Integrable (fun ω => |f ω - m|) P ∧
      (∫ ω, |f ω - m| ∂P) = deviation P (S N M t 0) := by
  let f := fun ω => height (N ω) (M ω) t y 0
  have hh : IdentDistrib f (S N M t 0) P P :=
    (IdentDistrib.of_ae_eq (site_integrable hm t y).aemeasurable
      (site_eq hm t y).symm).symm.trans (site_law hm t y)
  have hi := hh.symm.integrable_snd (site_integrable hm t 0)
  refine ⟨(hi.sub (integrable_const _)).abs,?_⟩
  have he := same_dev hh
  unfold deviation at he
  rw [hh.integral_eq] at he
  exact he

lemma prod_cost (hm : MarkedClocks α P N M) (t : Time) (y : ℤ)
    (σ : Measure (Profile ℝ)) [IsProbabilityMeasure σ] :
    let f := fun p : Ω × Profile ℝ => height (N p.1) (M p.1) t y 0
    let m := ∫ ω, S N M t 0 ω ∂P
    Integrable (fun p => |f p - m|) (P.prod σ) ∧
      (∫ p, |f p - m| ∂P.prod σ) = deviation P (S N M t 0) := by
  have hf := flat_cost hm t y
  refine ⟨hf.1.comp_fst σ, ?_⟩
  let g := fun ω => |height (N ω) (M ω) t y 0 - ∫ w, S N M t 0 w ∂P|
  change (∫ p : Ω × Profile ℝ, g p.1 ∂P.prod σ) = _
  rw [integral_fun_fst,probReal_univ,one_smul]
  exact hf.2

end FixedVariance

end TetrominoDeposition.Cell
