/-
Le Chen. General jars. Time change, adapted from Cell.GeneratorError and Cell.ErrorDerivative.
-/
module

public import TetrominoDeposition.Sh.Speed.GeneratorBarrier
public import TetrominoDeposition.Cell.CentreDuration

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Speed

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {A : Finset ℤ} {F : Profile ℝ → ℝ} {u U θ t : ℝ}

namespace Moment
variable {D a : ℝ}

structure Control (μ : Measure Mark) (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks)
    (u D : ℝ) : Prop where
  stable : ∀ {A F}, LocalRead A F → ∀ p, LocalRead (expanded A p) (F ∘ launch u p)
  formula : ∀ {A F}, LocalRead A F → Formula μ P N M u A F ∧
    ∀ θ, Formula μ P N M u A (expRead θ F)
  gain : ∀ {A F}, LocalRead A F → ∀ p t, 0 ≤ t →
    mean P N M u (F ∘ launch u p) t - mean P N M u F t ∈ Icc (0 : ℝ) D

def err (P : Measure Ω) (N : Ω → Counts) (M : Ω → Marks) (u θ a : ℝ)
    (F : Profile ℝ → ℝ) (t : ℝ) :=
  mean P N M u (expRead θ F) t - Real.exp (θ * mean P N M u F (a*t))

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma error_slope_le (h : Control μ P N M u D)
    (hf : LocalRead A F)
    (hθ : |θ| * D ≤ 1/2) (t : ℝ) (ht : 0 ≤ t) (hp : 0 < 1 + D * θ) :
    let a := 1 + D * θ
    let m := mean P N M u
    generator μ u A (fun G => m G t) (expRead θ F) -
      Real.exp (θ * m F (a*t)) *
        (θ * (generator μ u A (fun G => m G (a*t)) F * a)) ≤
      generator μ u A (fun G => err P N M u θ a G t) F := by
  intro a m
  simp only [generator,Finset.sum_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  obtain ⟨h₀,h₁⟩ := h.gain hf p (a*t) (mul_nonneg hp.le ht)
  have hb := launch_exp_gain (x:=m F (a*t)) h₀
    (show m (F ∘ launch u p) (a*t) - m F (a*t) ≤ D from
      h₁) hθ
  rw [add_sub_cancel] at hb
  change μ.real {p.2} * (m (expRead θ (F ∘ launch u p)) t -
    m (expRead θ F) t) - _ ≤ μ.real {p.2} *
      ((m (expRead θ (F ∘ launch u p)) t - Real.exp (θ * m (F ∘ launch u p) (a*t))) -
        (m (expRead θ F) t - Real.exp (θ * m F (a*t))))
  change _ ≤ Real.exp (θ * m F (a*t)) * (θ * ((m (F ∘ launch u p) (a*t) -
    m F (a*t)) * a)) at hb
  linarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ μ.real {p.2} from measureReal_nonneg)]

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure P] in
lemma error_derivative (h : Control μ P N M u D)
    (hf : LocalRead A F)
    (hθ : |θ| * D ≤ 1/2) (hp : 0 < 1 + D * θ) :
    let a := 1 + D * θ
    let d := err P N M u θ a
    ContinuousOn (d F) (Ici 0) ∧
    ∃ f' : ℝ → ℝ, ∀ t, 0 ≤ t → HasDerivWithinAt (d F) (f' t) (Ici t) t ∧
      f' t ≤ generator μ u A (fun G => d G t) F := by
  intro a d
  let m := mean P N M u
  obtain ⟨hm,he⟩ := h.formula hf
  have maps (t : ℝ) : MapsTo (fun x => a*x) (Ici t) (Ici (a*t)) :=
    fun _ hx => mul_le_mul_of_nonneg_left hx hp.le
  constructor
  · have hc := hm.1.comp (show ContinuousOn (fun x => a*x) (Ici 0) by fun_prop)
      (show MapsTo _ _ (Ici 0) from by simpa only [mul_zero] using maps 0)
    exact (he θ).1.sub (Real.continuous_exp.comp_continuousOn
      ((continuousOn_const (c:=θ)).mul hc))
  refine ⟨fun t => generator μ u A (fun G => m G t) (expRead θ F) -
    Real.exp (θ * m F (a*t)) * (θ * (generator μ u A (fun G => m G (a*t)) F * a)),
    fun t ht => ⟨?_,error_slope_le h hf hθ t ht hp⟩⟩
  have hl : HasDerivWithinAt (fun x => a*x) a (Ici t) t := by
    simpa using ((hasDerivAt_id' t).const_mul a).hasDerivWithinAt (s:=Ici t)
  have hh := (hm.2 (a*t) (mul_nonneg hp.le ht)).2.comp t hl (maps t)
  exact ((he θ).2 t ht).2.sub (hh.const_mul θ).exp

end Moment
end TetrominoDeposition.Sh.Speed
