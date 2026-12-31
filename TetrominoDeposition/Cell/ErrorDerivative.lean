/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.GeneratorError

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ D a t r : ℝ} {z : ℤ}

lemma error_derivative (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ))
    (hf : LocalRead A F) (hu : |u| ≤ U)
    (hθ : |θ| * gainBound α U ≤ 1/2) (hp : 0 < 1 + gainBound α U * θ) :
    let a := 1 + gainBound α U * θ
    let d := readError P N B u θ a
    ContinuousOn (d F) (Ici 0) ∧
    ∃ f' : ℝ → ℝ, ∀ t, 0 ≤ t → HasDerivWithinAt (d F) (f' t) (Ici t) t ∧
      f' t ≤ localGenerator α u A (fun G => d G t) F := by
  intro a d
  let m := readMean P N B u
  obtain ⟨hm,he,_⟩ := scoreGenerator α ha Ω P N B h u A F hf
  have maps (t : ℝ) : MapsTo (fun x => a*x) (Ici t) (Ici (a*t)) :=
    fun _ hx => mul_le_mul_of_nonneg_left hx hp.le
  constructor
  · have hc := hm.1.comp (show ContinuousOn (fun x => a*x) (Ici 0) by fun_prop)
      (show MapsTo _ _ (Ici 0) from by simpa only [mul_zero] using maps 0)
    exact (he θ).1.sub (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c:=θ)).mul hc))
  refine ⟨fun t => localGenerator α u A (fun G => m G t) (expRead θ F) -
    Real.exp (θ * m F (a*t)) * (θ * (localGenerator α u A (fun G => m G (a*t)) F * a)),
    fun t ht => ⟨?_,error_slope_le h ha hf hu hθ t⟩⟩
  have hl : HasDerivWithinAt (fun x => a*x) a (Ici t) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s:=Ici t)
  have hh := (hm.2 (a*t) (mul_nonneg hp.le ht)).2.comp t hl (maps t)
  exact ((he θ).2 t ht).2.sub (hh.const_mul θ).exp

end TetrominoDeposition.Cell
