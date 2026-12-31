/-
Le Chen. T:sh-order, I3, L:sh-i3. I3b. The sublinear error on a two-sided spatial window.
Book, Chapter 20. Specializes Sh.Equilibrium.{Uniform,Replace} to a constant slope.
-/
module

public import TetrominoDeposition.Sh.UprightEquilibriumTarget
public import TetrominoDeposition.Mix.ZeroAssembly

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.UprightStrict

open Graphical Speed Ages

universe u

def spread (a : ℝ) (m : ℕ) (p : Profile ℝ) : ℝ := ⨆ j : Finset.Icc (-(m:ℤ)) m, |p j - a * j|

lemma spread_nonneg (a : ℝ) (m : ℕ) (p : Profile ℝ) : 0 ≤ spread a m p :=
  Real.iSup_nonneg fun _ => abs_nonneg _

lemma near_spread (a : ℝ) {m : ℕ} (p : Profile ℝ) {x : ℤ} (hx : |x| ≤ (m : ℤ)) :
    |p x - a * x| ≤ spread a m p :=
  le_ciSup (f := fun j : Finset.Icc (-(m:ℤ)) m => |p j - a * j|) (Set.finite_range _).bddAbove
    ⟨x, Finset.mem_Icc.2 (abs_le.1 hx)⟩

lemma move_measurable (i : ℤ) :
    Measurable (fun p : Profile ℝ => repin (Graphical.shift i p)) :=
  Measurable.of_eval fun j => (measurable_pi_apply (j+i)).sub (measurable_pi_apply (0+i))

/-- Removing the slope commutes with translation followed by repinning. The resulting
law has zero block average, so the two-sided maximal estimate applies. -/
lemma attains_spread {e : ℝ} {ν : Measure (Profile ℝ)} [IsProbabilityMeasure ν]
    (h : Upright.Equilibrium.Attains.{u} e ν) :
    (∀ m, Integrable (fun p => spread e m p) ν) ∧
      Tendsto (fun m : ℕ => (∫ p, spread e m p ∂ν) / m) atTop (𝓝 0) := by
  obtain ⟨-, h0, hs, hi, fwd, -⟩ := h
  let S : Profile ℝ → Profile ℝ := fun p j => p j - e * j
  have hS : Measurable S := Measurable.of_eval fun j => (measurable_pi_apply j).sub_const _
  let μ := ν.map S
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2 inferInstance
  have e0 : ∀ᵐ p ∂μ, p 0 = 0 := by
    rw [ae_map_iff hS.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact h0.mono fun p hp => by simp [S, hp]
  have sh (i : ℤ) : MeasurePreserving (fun p => repin (Graphical.shift i p)) μ μ := by
    let D : Profile ℝ → Profile ℝ := fun p => repin (Graphical.shift i p)
    have comm : D ∘ S = S ∘ D := by
      funext p j
      simp only [D, S, Function.comp, repin, Graphical.shift]
      push_cast
      ring
    have hm : Measurable D := move_measurable i
    have hm' : ν.map D = ν := (hs i).map_eq
    refine ⟨hm, ?_⟩
    change (ν.map S).map D = ν.map S
    rw [Measure.map_map hm hS, comm, ← Measure.map_map hS hm, hm']
  have co (i : ℤ) : Integrable (fun p : Profile ℝ => p i) μ :=
    (integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable hS.aemeasurable).2
      ((hi i).sub (integrable_const (e * i)))
  have av : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∫ p, |p n| ∂μ) atTop (𝓝 0) := by
    refine fwd.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    have hm : Measurable fun p : Profile ℝ => |p n| :=
      continuous_abs.measurable.comp (measurable_pi_apply _)
    rw [integral_map hS.aemeasurable hm.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [S]
    rw [show p n / n - e = (n:ℝ)⁻¹ * (p n - e * ((n:ℤ):ℝ)) by push_cast; field_simp,
      abs_mul, abs_of_pos (inv_pos.2 hn')]
  obtain ⟨hint, hlim⟩ := Mix.ZeroRays.spatial_mean e0 sh co av
  have hM (m : ℕ) : Measurable fun p : Profile ℝ => ⨆ j : Finset.Icc (-(m:ℤ)) m, |p j| :=
    Measurable.iSup fun j => continuous_abs.measurable.comp (measurable_pi_apply _)
  refine ⟨fun m => ?_, ?_⟩
  · exact (integrable_map_measure (hM m).aestronglyMeasurable hS.aemeasurable).1 (hint m)
  · refine hlim.congr fun m => ?_
    rw [integral_map hS.aemeasurable (hM m).aestronglyMeasurable]
    rfl

end TetrominoDeposition.Sh.UprightStrict
