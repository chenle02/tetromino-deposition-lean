/-
Le Chen. Averaging a simultaneous upper bound over the initial profiles. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Speed.RaysAssembly.Interfaces
import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace TetrominoDeposition.Speed.RaysCost

open Graphical Cell Ages Rays

variable {E : Type*} [MeasurableSpace E] {P : Measure E}

def Vanishes (P : Measure E) (G : ℝ → E → ℝ) : Prop :=
  (∀ᶠ T : ℝ in atTop, Integrable (G T) P) ∧
    Tendsto (fun T => ∫ z, G T z ∂P) atTop (𝓝 0)

lemma Vanishes.add {F G : ℝ → E → ℝ} (hf : Vanishes P F) (hg : Vanishes P G) :
    Vanishes P (fun T z => F T z + G T z) := by
  constructor
  · filter_upwards [hf.1,hg.1] with T i j using i.add j
  · have h := hf.2.add hg.2
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [hf.1,hg.1] with T i j using (integral_add i j).symm

lemma Vanishes.comp {E' : Type*} [MeasurableSpace E'] {Q : Measure E'} {g : E' → E}
    {G : ℝ → E → ℝ} (h : Vanishes P G) (hg : MeasurePreserving g Q P) :
    Vanishes Q (fun T z => G T (g z)) := by
  constructor
  · filter_upwards [h.1] with T i using hg.integrable_comp_of_integrable i
  · refine h.2.congr' ?_
    filter_upwards [h.1] with T i
    have hm := i.aestronglyMeasurable
    rw [← hg.map_eq] at hm
    have eq := integral_map hg.measurable.aemeasurable hm
    rw [hg.map_eq] at eq
    exact eq

/-- First obtain a full measure set of clocks valid for all endpoints.
Then average the bound on that set, including the case of an empty box. -/
lemma average_cost {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
    [IsProbabilityMeasure P] {A u ν h : ℝ} {G : ℝ → E × Ω → ℝ}
    (hg : Vanishes (P.prod X.law) G) (hn : ∀ T z, 0 ≤ G T z)
    (hb : ∀ᶠ T : ℝ in atTop, ∀ᵐ z ∂P.prod X.law,
      ∀ x y : ℤ, box ν A T (D X u T) x y → ∀ q, X.HasScore 0 T u x y z.2 q →
        q - T * X.speed u + h/4 * |(x : ℝ) - y - T * ν| ≤ D X u T * G T z) :
    ∃ R : ℝ → Ω → ℝ,
      Tendsto (fun T => ∫ ω, |R T ω| ∂X.law) atTop (𝓝 0) ∧
      ∀ᶠ T : ℝ in atTop, Integrable (R T) X.law ∧
        ∀ᵐ ω ∂X.law, ∀ x y : ℤ, box ν A T (D X u T) x y →
          ∀ q, X.HasScore 0 T u x y ω q →
            q - T * X.speed u + h/4 * |(x : ℝ) - y - T * ν| ≤ D X u T * R T ω := by
  refine ⟨fun T ω => ∫ p, G T (p,ω) ∂P, ?_, ?_⟩
  · refine hg.2.congr' ?_
    filter_upwards [hg.1] with T i
    refine (integral_prod_symm (G T) i).trans (integral_congr_ae ?_)
    filter_upwards with ω
    exact (abs_of_nonneg (integral_nonneg fun p => hn T (p,ω))).symm
  · filter_upwards [hg.1,hb] with T i b
    refine ⟨i.integral_prod_right, ?_⟩
    have swap : MeasurePreserving Prod.swap (X.law.prod P) (P.prod X.law) :=
      Measure.measurePreserving_swap
    have hs := Measure.ae_ae_of_ae_prod (swap.quasiMeasurePreserving.ae b)
    filter_upwards [i.prod_left_ae,hs] with ω hi hω x y hx q hq
    have he := integral_mono_ae (integrable_const (μ := P)
      (q - T * X.speed u + h/4 * |(x : ℝ) - y - T * ν|))
      (hi.const_mul (D X u T)) (hω.mono fun _ hp => hp x y hx q hq)
    rw [integral_const,probReal_univ,one_smul,integral_const_mul] at he
    exact he

end TetrominoDeposition.Speed.RaysCost
