/-
Le Chen. T:sh-order, SQ3 unit W1. The stationary anchor profile and its Gaussian walk. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorWalkTarget
public import TetrominoDeposition.Gaussian.ProfileInputClosure
public import TetrominoDeposition.Gaussian.StepClosure
public import TetrominoDeposition.Gaussian.WalkClosure
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh

open Graphical Endgame
open Ages (repin)

universe u

variable {σ : Gaussian.Law}

/-- The increments of the profile are centred, as their averages over long blocks vanish. -/
lemma AnchorAttains.mean_zero (h : AnchorAttains.{u} 0 σ) (i : ℤ) : ∫ X, X i ∂σ = 0 := by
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

/-- V1 at every left endpoint. -/
lemma AnchorProfile.moments {c : ℝ} {C : ℝ → ℝ} (hC : AnchorProfileMoments.{u} c C)
    (h : AnchorProfile.{u} σ) : Cell.SpatialMoments σ id fun p => C p ^ (p : ℝ) := by
  intro p hp y m hm
  have p1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have p0 : (0 : ℝ) < p := by linarith
  obtain ⟨mem, -, -, le⟩ := hC σ h.1 h.2 p p1 m hm
  have law := h.1.2.2.1 y
  have e : (fun X : Profile ℝ => id X (y + m) - id X y) =
      (fun X : Profile ℝ => X m) ∘ fun X => repin (shift y X) := by
    funext X
    simp [repin, shift, add_comm]
  have int : Integrable (fun X : Profile ℝ => |X m| ^ (p : ℝ)) σ := by
    simpa [ENNReal.toReal_ofReal p0.le] using
      mem.integrable_norm_rpow (ENNReal.ofReal_pos.2 p0).ne' ENNReal.ofReal_ne_top
  have nn : 0 ≤ ∫ X : Profile ℝ, |X m| ^ (p : ℝ) ∂σ := integral_nonneg fun X => by positivity
  have norm : lpNorm (fun X : Profile ℝ => X m) (ENNReal.ofReal p) σ =
      (∫ X : Profile ℝ, |X m| ^ (p : ℝ) ∂σ) ^ (p : ℝ)⁻¹ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.2 p0).ne' ENNReal.ofReal_ne_top
      mem.aestronglyMeasurable, ENNReal.toReal_ofReal p0.le]
    simp only [Real.norm_eq_abs]
  rw [norm] at le
  have bound : ∫ X : Profile ℝ, |X m| ^ (p : ℝ) ∂σ ≤ C p ^ (p : ℝ) * √(m : ℝ) ^ (p : ℝ) := by
    have s : 0 < √(m : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hm)
    have c0 : 0 ≤ C p := nonneg_of_mul_nonneg_left ((Real.rpow_nonneg nn _).trans le) s
    rw [← Real.mul_rpow c0 s.le]
    exact (Real.rpow_inv_le_iff_of_pos nn (by positivity) p0).1 le
  rw [e]
  refine ⟨(measurable_pi_apply (m : ℤ)).comp_aemeasurable law.aemeasurable, ?_, ?_⟩
  · exact law.integrable_comp int
  · exact (law.integral_comp int.aestronglyMeasurable).trans_le bound

/-- The properties of P that need V1 alone. -/
lemma AnchorProfile.input (hq : AnchorSpatialMoments.{u}) (h : AnchorProfile.{u} σ) :
    Gaussian.ProfileInput σ ∧ Oscillation σ := by
  obtain ⟨⟨c, -, C, c0, -, -, -, -, hC, -⟩, -⟩ := hq
  have _ := h.1.1
  have osc : Oscillation σ := Cell.spatialOscillation.{0}.2.1 _ σ (h.moments hC)
  obtain ⟨K, K0, h4⟩ := Gaussian.fourth_oscillation osc
  refine ⟨⟨h.1.2.1, fun i => ⟨h.1.2.2.2.1 i, h.1.mean_zero i⟩, fun j => ?_, c, K, c0, K0,
    fun n hn => ⟨(hC σ h.1 h.2 1 le_rfl n hn).2.1, h4 n hn⟩⟩, osc⟩
  have e : (fun (X : Profile ℝ) i => X (j + i) - X j) = fun X => repin (shift j X) := by
    funext X i
    simp [repin, shift, add_comm]
  rw [e]
  exact (h.1.2.2.1 j).map_eq

/-- **Unit W1.** -/
theorem anchorWalk : AnchorWalk.{u} := by
  intro hq hm σ h
  have _ := h.1.1
  obtain ⟨input, osc⟩ := h.input hq
  obtain ⟨δ, h0, h1, mix⟩ := hm σ h.1 h.2
  obtain ⟨D, step⟩ := Gaussian.conditionalStepVariance σ δ h0 h1 input mix
  obtain ⟨ν, hν, walk⟩ := Gaussian.walkExists D step.1
  exact ⟨h.1.1, input, osc, fun Ω _ P _ N hN n => h.1.2.2.2.2.2 Ω P N hN n, δ, D, h0, h1, mix,
    step, ν, hν, walk, Gaussian.profileSupply.{0}.2.2 D ν walk⟩

end TetrominoDeposition.Sh
