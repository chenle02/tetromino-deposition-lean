/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). At each slope interior to no affine interval
of the speed a law attains the slope, and its mean gain in time s is s g(e). The rate is the
mean of the speed at the random slope A. With the loss of gradient, E g(A) + |E A - e| ≤ g(e),
so A = e. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Closure
public import TetrominoDeposition.Sh.Equilibrium.Loss

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh

universe u

namespace Equilibrium

open Graphical Cell Speed Ages

lemma line_move (e : ℝ) (d : ℤ) : repin (shift d (line e)) = line e := by
  funext x
  simp only [repin, shift, line]
  push_cast
  ring

/-- If no space of the universe carries the clocks, the line itself will do. -/
lemma attained_empty (r e : ℝ)
    (no : ¬ ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Counts), Clocks P N) :
    ∃ ν : Measure (Profile ℝ), AnchorAttains.{u} e ν ∧ AnchorGain.{u} r ν := by
  refine ⟨Measure.dirac (line e), ⟨inferInstance, ?_, fun d => ?_, fun i => ?_, ?_, ?_⟩, ?_⟩
  · rw [ae_dirac_iff (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
    simp [line]
  · have m : Measurable fun p : Profile ℝ => repin (shift d p) := (move_continuous d).measurable
    refine ⟨m.aemeasurable, ?_⟩
    rw [Measure.map_dirac' m, line_move]
  · exact (integrable_const (line e i)).congr (ae_eq_dirac' (measurable_pi_apply i)).symm
  · have h (n : ℕ) : ∫ p : Profile ℝ, |p n / n - e| ∂Measure.dirac (line e) =
        |line e n / n - e| := integral_dirac' _ _ (by fun_prop :
          Measurable fun p : Profile ℝ => |p n / n - e|).stronglyMeasurable
    simp only [h]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [line, Int.cast_natCast]
    rw [mul_div_cancel_right₀ _ this, sub_self, abs_zero]
  · exact fun Ω m P hP N hc => absurd ⟨Ω, m, P, hP, N, hc⟩ no
  · exact fun Ω m P hP N hc => absurd ⟨Ω, m, P, hP, N, hc⟩ no

/-- **A law at each slope interior to no affine interval.** -/
theorem slope_attained (hp : PathMaxima) (hs : ScoreMaxima) (hb : AnchorBondMoment.{u})
    {g : ℝ → ℝ} (hg : SpeedIs.{u} g) {e : ℝ} (na : NotInteriorAffine g e) :
    ∃ ν : Measure (Profile ℝ), AnchorAttains.{u} e ν ∧ AnchorGain.{u} (g e) ν := by
  by_cases ex : ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (_ : IsProbabilityMeasure P) (N : Ω → Counts), Clocks P N
  swap
  · exact attained_empty _ _ ex
  obtain ⟨Ω, _, P, _, N, hc⟩ := ex
  obtain ⟨-, -, -, -, -, gc, lip, -⟩ := hg Ω P N hc
  obtain ⟨ν, h, hm, φ, hφ, hl⟩ := grid_limit hp hb hc e
  obtain ⟨A, hAm, hA, mean, -, av, hi, small⟩ := spatial_uniform h hm
  obtain ⟨iG, rate⟩ := rate_mean hp hs hc h (fun t => limit_invariant hp hc e hφ hl hc t)
    hg hAm hA hi small
  have loss := rate_loss hp hs hc hg e hφ h hm hl
  rw [rate, ← mean] at loss
  have ec (p : Profile ℝ) : e + (A p - e) = A p := by ring
  have A0 : (fun p => A p - e) =ᵐ[(ν : Measure (Profile ℝ))] 0 := by
    refine Mix.ZeroRays.slope_vanish gc lip na (hA.sub (integrable_const e)) ?_ ?_
    · simpa only [ec] using iG
    · simp only [ec]
      rw [integral_sub hA (integrable_const e)]
      simpa using loss
  have Ae : ∀ᵐ p ∂(ν : Measure (Profile ℝ)), A p = e := A0.mono fun p hp => sub_eq_zero.1 hp
  refine ⟨ν, ⟨inferInstance, h.1, fun d => ⟨(move_continuous d).measurable.aemeasurable, hm d⟩,
    moderate_height h, ?_, fun Ω' _ P' _ N' hc' t => limit_invariant hp hc e hφ hl hc' t⟩,
    fun Ω' _ P' _ N' hc' s i => ⟨rise_integrable hp hc' h s i, ?_⟩⟩
  · refine av.congr fun n => integral_congr_ae (Ae.mono fun p hp => ?_)
    simp only [hp]
  · have inv (t : Time) := limit_invariant hp hc e hφ hl hc' t
    have r := (rate_mean hp hs hc' h inv hg hAm hA hi small).2
    rw [integral_congr_ae (Ae.mono fun p hp => congrArg g hp)] at r
    simp only [integral_const, probReal_univ, one_smul] at r
    change meanRise P' N' ν s i = s * g e
    rw [rise_linear hp hc' h inv s i, rise_site hp hc' h inv 1 i, r]

end Equilibrium

/-- The existence part of the first clause of E2, with no hypothesis. The affine rays are left. -/
theorem slopeLaws : ∃ g : ℝ → ℝ, Equilibrium.SpeedIs.{u} g ∧ ∀ e : ℝ,
    Speed.NotInteriorAffine g e →
      ∃ ν : Measure (Graphical.Profile ℝ), AnchorAttains.{u} e ν ∧ AnchorGain.{u} (g e) ν := by
  obtain ⟨g, hg⟩ := Equilibrium.speed_exists anchorSpeeds
  exact ⟨g, hg, fun e na =>
    Equilibrium.slope_attained pathMaxima scoreMaxima anchorBondMoment hg na⟩

end TetrominoDeposition.Sh
