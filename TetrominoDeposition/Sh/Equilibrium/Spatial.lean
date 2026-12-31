/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). The spatial mean of a law of pinned profiles
that is stationary in space. The block averages on both sides of zero converge in L¹ to one
random slope A, unchanged by shifts, with the mean of a gradient. That A is constant is a
later step. The argument is that of `Speed.spatial_average`, which is stated for slope limits
of diagrams. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Equilibrium.Invariance

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Equilibrium

open Graphical Speed Ages

variable {ν : ProbabilityMeasure (Profile ℝ)} {B : ℝ≥0}

lemma moderate_grad (h : ν ∈ Moderate B) (j : ℤ) :
    Integrable (fun p => grad p j) (ν : Measure (Profile ℝ)) :=
  ⟨(grad_continuous j).measurable.aestronglyMeasurable, (h.2 j).trans_lt ENNReal.coe_lt_top⟩

/-- Every height is integrable, since the profile is pinned. -/
lemma moderate_height (h : ν ∈ Moderate B) (i : ℤ) :
    Integrable (fun p : Profile ℝ => p i) (ν : Measure (Profile ℝ)) := by
  induction i using Int.induction_on with
  | zero => exact (integrable_zero _ _ _).congr (h.1.mono fun p hp => hp.symm)
  | succ i ih =>
    refine (ih.add (moderate_grad h i)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.add_apply, grad]; ring
  | pred i ih =>
    refine (ih.sub (moderate_grad h (-(i:ℤ) - 1))).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.sub_apply, grad, sub_add_cancel]; ring

lemma move_preserving (hs : ∀ d, (ν : Measure (Profile ℝ)).map (move d) = ν) (d : ℤ) :
    MeasurePreserving (move d) (ν : Measure (Profile ℝ)) ν :=
  ⟨(move_continuous d).measurable, hs d⟩

/-- The random slope of the law, from both sides. -/
theorem spatial_slope (h : ν ∈ Moderate B)
    (hs : ∀ d, (ν : Measure (Profile ℝ)).map (move d) = ν) :
    ∃ A : Profile ℝ → ℝ, Integrable A (ν : Measure (Profile ℝ)) ∧
      ∫ p, A p ∂(ν : Measure (Profile ℝ)) = ∫ p, grad p 0 ∂(ν : Measure (Profile ℝ)) ∧
      (∀ n : ℕ, (A ∘ move n) =ᵐ[(ν : Measure (Profile ℝ))] A) ∧
      Tendsto (fun n : ℕ => ∫ p, |p n / n - A p| ∂(ν : Measure (Profile ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => ∫ p, |-p (-(n:ℤ)) / n - A p| ∂(ν : Measure (Profile ℝ)))
        atTop (𝓝 0) := by
  have hσ : MeasurePreserving shiftMap (ν : Measure (Profile ℝ)) ν := move_preserving hs 1
  have hg := moderate_grad h 0
  obtain ⟨A, hA, hmean, hT⟩ := l1_meanErgodic hσ hg
  have hinv := l1_limit_invariant hσ hg hA hT
  have hmove (n : ℕ) : (A ∘ move n) =ᵐ[(ν : Measure (Profile ℝ))] A := by
    filter_upwards [iterate_invariant hσ hinv n, h.1] with p hp h0
    have e : shiftMap^[n] p = move n p := by
      have h1 : repin p = p := funext fun j => by simp only [repin, h0, sub_zero]
      conv_lhs => rw [← h1]
      exact iterate_repin n p
    rw [Function.comp_apply, e] at hp
    exact hp
  have hfwd : Tendsto (fun n : ℕ => ∫ p, |p n / n - A p| ∂(ν : Measure (Profile ℝ)))
      atTop (𝓝 0) := by
    refine hT.congr fun n => integral_congr_ae (h.1.mono fun p hp => ?_)
    simp only [birkhoffAverage, birkhoffSum_grad, smul_eq_mul, hp, sub_zero, div_eq_inv_mul]
  refine ⟨A, hA, hmean, hmove, hfwd, hfwd.congr fun n => ?_⟩
  have hψ := move_preserving hs (-(n:ℤ))
  have hF : AEStronglyMeasurable (fun p : Profile ℝ => |p n / n - A p|)
      (ν : Measure (Profile ℝ)) := by
    have hm : Measurable fun p : Profile ℝ => p n / n := by fun_prop
    exact continuous_abs.comp_aestronglyMeasurable
      (hm.aestronglyMeasurable.sub hA.aestronglyMeasurable)
  rw [← integral_comp_preserving hψ hF]
  refine integral_congr_ae ?_
  filter_upwards [hψ.quasiMeasurePreserving.ae_eq_comp (hmove n), h.1] with p hp h0
  have e : move n (move (-(n:ℤ)) p) = p := by
    funext j
    simp only [move, repin, shift]
    ring_nf
    rw [h0, sub_zero]
  have hp' : A (move n (move (-(n:ℤ)) p)) = A (move (-(n:ℤ)) p) := hp
  rw [e] at hp'
  rw [← hp']
  simp only [move, repin, shift, add_neg_cancel, zero_add, h0, zero_sub]

end TetrominoDeposition.Sh.Equilibrium
