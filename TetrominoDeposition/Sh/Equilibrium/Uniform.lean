/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). A stationary law of pinned profiles stays
close to its random slope A on whole windows: the mean of the maximum of |p(j) - A j| over |j|
≤ m is o(m). The profile less A j is pinned and stationary and has average zero, so
`Mix.ZeroRays.spatial_mean` applies to its law. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Mix.ZeroAssembly
public import TetrominoDeposition.Sh.Equilibrium.Spatial

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Speed Ages

variable {ν : ProbabilityMeasure (Profile ℝ)} {B : ℝ≥0}

/-- The profile less the line of its random slope. -/
def level0 (A : Profile ℝ → ℝ) (p : Profile ℝ) : Profile ℝ := fun j => p j - A p * j

/-- The largest distance from the line of slope a on the window [-m,m]. -/
def spread (a : ℝ) (m : ℕ) (p : Profile ℝ) : ℝ := ⨆ j : Finset.Icc (-(m:ℤ)) m, |p j - a * j|

/-- **The random slope, uniformly on windows.** -/
theorem spatial_uniform (h : ν ∈ Moderate B)
    (hs : ∀ d, (ν : Measure (Profile ℝ)).map (move d) = ν) :
    ∃ A : Profile ℝ → ℝ, Measurable A ∧ Integrable A (ν : Measure (Profile ℝ)) ∧
      ∫ p, A p ∂(ν : Measure (Profile ℝ)) = ∫ p, grad p 0 ∂(ν : Measure (Profile ℝ)) ∧
      (∀ d : ℤ, ∀ᵐ p ∂(ν : Measure (Profile ℝ)), A (move d p) = A p) ∧
      Tendsto (fun n : ℕ => ∫ p, |p n / n - A p| ∂(ν : Measure (Profile ℝ))) atTop (𝓝 0) ∧
      (∀ m, Integrable (fun p => spread (A p) m p) (ν : Measure (Profile ℝ))) ∧
      Tendsto (fun m : ℕ => (∫ p, spread (A p) m p ∂(ν : Measure (Profile ℝ))) / m)
        atTop (𝓝 0) := by
  obtain ⟨A₀, hA₀, hmean, hinv, hfwd, -⟩ := spatial_slope h hs
  let A := hA₀.aestronglyMeasurable.aemeasurable.mk A₀
  have hAm : Measurable A := hA₀.aestronglyMeasurable.aemeasurable.measurable_mk
  have hAe : A₀ =ᵐ[(ν : Measure (Profile ℝ))] A := hA₀.aestronglyMeasurable.aemeasurable.ae_eq_mk
  have hA : Integrable A (ν : Measure (Profile ℝ)) := hA₀.congr hAe
  have back (d : ℤ) {p : Profile ℝ} (h0 : p 0 = 0) : move d (move (-d) p) = p := by
    funext j
    simp only [move, repin, shift]
    ring_nf
    rw [h0, sub_zero]
  have pos (n : ℕ) : ∀ᵐ p ∂(ν : Measure (Profile ℝ)), A (move n p) = A p := by
    filter_upwards [hinv n, hAe, (move_preserving hs n).quasiMeasurePreserving.ae_eq_comp hAe]
      with p h1 h2 h3
    have h1' : A₀ (move n p) = A₀ p := h1
    have h3' : A₀ (move n p) = A (move n p) := h3
    rw [← h3', h1', h2]
  have inv (d : ℤ) : ∀ᵐ p ∂(ν : Measure (Profile ℝ)), A (move d p) = A p := by
    obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
    · exact pos n
    · filter_upwards [(move_preserving hs (-(n:ℤ))).quasiMeasurePreserving.ae (pos n), h.1]
        with p hp h0
      rw [back n h0] at hp
      exact hp.symm
  have fwd : Tendsto (fun n : ℕ => ∫ p, |p n / n - A p| ∂(ν : Measure (Profile ℝ)))
      atTop (𝓝 0) :=
    hfwd.congr fun n => integral_congr_ae (hAe.mono fun p hp => by simp only [hp])
  have hS : Measurable (level0 A) := Measurable.of_eval fun j =>
    (measurable_pi_apply j).sub (hAm.mul_const _)
  let μ := (ν : Measure (Profile ℝ)).map (level0 A)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).2
    inferInstance
  have e0 : ∀ᵐ p ∂μ, p 0 = 0 := by
    rw [ae_map_iff hS.aemeasurable (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    exact h.1.mono fun p hp => by simp [level0, hp]
  have sh (i : ℤ) : MeasurePreserving (fun p => repin (Graphical.shift i p)) μ μ := by
    refine ⟨(move_continuous i).measurable, ?_⟩
    change ((ν : Measure (Profile ℝ)).map (level0 A)).map (move i) = _
    rw [Measure.map_map (move_continuous i).measurable hS]
    have e : move i ∘ level0 A =ᵐ[(ν : Measure (Profile ℝ))] level0 A ∘ move i := by
      filter_upwards [inv i] with p hp
      funext j
      change level0 A p (j + i) - level0 A p (0 + i) = move i p j - A (move i p) * j
      rw [hp]
      simp only [level0, move, repin, shift]
      push_cast
      ring
    rw [Measure.map_congr e, ← Measure.map_map hS (move_continuous i).measurable, hs i]
  have co (i : ℤ) : Integrable (fun p : Profile ℝ => p i) μ :=
    (integrable_map_measure (measurable_pi_apply i).aestronglyMeasurable hS.aemeasurable).2
      ((moderate_height h i).sub (hA.mul_const _))
  have av : Tendsto (fun n : ℕ => (n:ℝ)⁻¹ * ∫ p, |p n| ∂μ) atTop (𝓝 0) := by
    refine fwd.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := Nat.cast_pos.2 hn
    have hm : Measurable fun p : Profile ℝ => |p n| :=
      continuous_abs.measurable.comp (measurable_pi_apply _)
    rw [integral_map hS.aemeasurable hm.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [level0]
    rw [show p n / n - A p = (n:ℝ)⁻¹ * (p n - A p * ((n:ℤ):ℝ)) by push_cast; field_simp,
      abs_mul, abs_of_pos (inv_pos.2 hn')]
  obtain ⟨hint, hlim⟩ := Mix.ZeroRays.spatial_mean e0 sh co av
  have hM (m : ℕ) : Measurable fun p : Profile ℝ => ⨆ j : Finset.Icc (-(m:ℤ)) m, |p j| :=
    Measurable.iSup fun j => continuous_abs.measurable.comp (measurable_pi_apply _)
  refine ⟨A, hAm, hA, (integral_congr_ae hAe).symm.trans hmean, inv, fwd, fun m => ?_, ?_⟩
  · exact (integrable_map_measure (hM m).aestronglyMeasurable hS.aemeasurable).1 (hint m)
  · refine hlim.congr fun m => ?_
    rw [integral_map hS.aemeasurable (hM m).aestronglyMeasurable]
    rfl

end TetrominoDeposition.Sh.Equilibrium
