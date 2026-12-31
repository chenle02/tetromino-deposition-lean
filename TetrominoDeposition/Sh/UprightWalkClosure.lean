/-
Le Chen. T:sh-order, I16a proved: the bar's stationary profile and its Gaussian walk.
Book, Chapter 20. The bar's copy of `AnchorWalkClosure`.
-/
module

public import TetrominoDeposition.Sh.UprightAges.Field
public import TetrominoDeposition.Gaussian.ProfileInputClosure
public import TetrominoDeposition.Gaussian.StepClosure
public import TetrominoDeposition.Gaussian.WalkClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Endgame Upright.Age
open Ages (repin)

universe u

variable {σ : Gaussian.Law}

namespace Upright.Age

/-- The increments of the profile are centred, as their averages over long blocks vanish. -/
lemma mean_zero (h : Equilibrium.Attains.{u} 0 σ) (i : ℤ) : ∫ X, X i ∂σ = 0 := by
  obtain ⟨_, h0, law, int, lim, -⟩ := h
  let e : ℤ → ℝ := fun i => ∫ X, X i ∂σ
  have add (d i : ℤ) : e (i + d) = e i + e d := by
    have m : AEStronglyMeasurable (fun X : Profile ℝ => X i) σ := (int i).aestronglyMeasurable
    have a := (law d).integral_comp m
    have b : ∫ X, (repin (shift d X)) i ∂σ = e (i + d) - e d := by
      simp only [repin, shift, zero_add]
      exact integral_sub (int _) (int _)
    have : e (i + d) - e d = e i := b.symm.trans a
    linarith
  have mul (n : ℕ) : e n = n * e 1 := by
    induction n with
    | zero => simpa [e] using integral_eq_zero_of_ae h0
    | succ n ih => push_cast; rw [add 1 n, ih]; ring
  have one : e 1 = 0 := by
    refine abs_nonpos_iff.1 (ge_of_tendsto lim ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have p : (n : ℝ) ≠ 0 := by positivity
    calc |e 1| = |∫ X, X n / n - 0 ∂σ| := by
          simp only [sub_zero]
          rw [integral_div, show ∫ X, X n ∂σ = n * e 1 from mul n, mul_div_cancel_left₀ _ p]
      _ ≤ _ := abs_integral_le_integral_abs
  have nat (n : ℕ) : e n = 0 := by rw [mul, one, mul_zero]
  obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
  · exact nat n
  · have a := add n (-n)
    rw [neg_add_cancel, nat n] at a
    have := nat 0
    simp only [Nat.cast_zero] at this
    exact (by linarith : e (-n) = 0)

/-- The moments of I8 at every left end, for one law. The constants may depend on p only. -/
lemma profile_moments {C : ℝ → ℝ} (h : UprightProfile.{u} σ)
    (hC : Roughness σ C) :
    Cell.SpatialMoments σ id fun p => C p ^ (p : ℝ) := by
  intro p hp y m hm
  obtain ⟨mem, le⟩ := hC p (by exact_mod_cast (by omega : 1 ≤ p)) m hm
  have := Adjacent.moment_pull (h.1.2.2.1 y) (Adjacent.norm_moment (by omega) hm mem le)
  simpa [repin, shift, add_comm] using this

/-- The properties of P that need the moments of I8 alone. -/
lemma profile_input (hq : Spatial.ProfileMoments.{u}) (h : UprightProfile.{u} σ) :
    Gaussian.ProfileInput σ ∧ Oscillation σ := by
  obtain ⟨c, c0, hC⟩ := hq
  choose! C C0 hC using hC
  have _ := h.1.1
  have osc : Oscillation σ := Cell.spatialOscillation.{0}.2.1 _ σ (profile_moments h (C := C)
    fun p hp n hn => ⟨(hC p hp σ h.1 h.2 n hn).1, (hC p hp σ h.1 h.2 n hn).2.2.2⟩)
  obtain ⟨K, K0, h4⟩ := Gaussian.fourth_oscillation osc
  refine ⟨⟨h.1.2.1, fun i => ⟨h.1.2.2.2.1 i, mean_zero h.1 i⟩, fun j => ?_, c, K, c0, K0,
    fun n hn => ⟨(hC 1 le_rfl σ h.1 h.2 n hn).2.1, h4 n hn⟩⟩, osc⟩
  have e : (fun (X : Profile ℝ) i => X (j + i) - X j) = fun X => repin (shift j X) := by
    funext X i
    simp [repin, shift, add_comm]
  rw [e]
  exact (h.1.2.2.1 j).map_eq

end Upright.Age

theorem uprightFlatOscillation (h : Upright.FlatMoments.{u}) : UprightFlatOscillation.{u} := by
  choose! C C0 hC using h
  have hC : Moments.{u} C := fun p hp => hC p hp
  intro q hq
  obtain ⟨K, hK, h⟩ := Cell.spatialOscillation.{u}.1 (fun p => C p ^ (p : ℝ)) q hq
  refine ⟨K, hK, fun Ω _ P _ N hN t ht n hn y => ?_⟩
  obtain ⟨m, i, l⟩ := h Ω P _ (flat_moments hC hN ht) n hn y
  have e : (fun ω => Gaussian.oscillation n y (flat N t ω)) =ᵐ[P]
      fun ω => Gaussian.oscillation n y fun i => Upright.field N t 0 i ω :=
    (field_flat hN).mono fun ω h => congrArg _ (funext fun i => (h t i).symm)
  have e' := e.mono fun ω h => congrArg (fun x : ℝ => |x| ^ q) h
  exact ⟨m.congr e, i.congr e', (integral_congr_ae e').symm.trans_le l⟩

/-- **I16a.** -/
theorem uprightWalk : UprightWalk.{u} := by
  refine ⟨uprightFlatOscillation, fun hq hm σ h => ?_⟩
  have _ := h.1.1
  obtain ⟨input, osc⟩ := profile_input hq h
  obtain ⟨δ, h0, h1, mix⟩ := hm σ h.1 h.2
  obtain ⟨D, step⟩ := Gaussian.conditionalStepVariance σ δ h0 h1 input mix
  obtain ⟨ν, hν, walk⟩ := Gaussian.walkExists D step.1
  exact ⟨h.1.1, input, osc, fun Ω _ P _ N hN n => h.1.2.2.2.2.2 Ω P N hN n, δ, D, h0, h1, mix,
    step, ν, hν, walk, Gaussian.profileSupply.{0}.2.2 D ν walk⟩

end TetrominoDeposition.Sh
