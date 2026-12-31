/-
Le Chen. I6. Adapted from Sh/Lower/IdentitySum. Book, Chapter 20. Use the lattice
identity of E:power-tie-sum (Chapter 13), following the argument of Cell.MeanRemainder and
Cell.ExpectedPowers for centred variables.
-/
module

public import TetrominoDeposition.Sh.UprightLowerTarget
public import TetrominoDeposition.Cell.LatticePower
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical Cell.Competition

universe u

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ}

/-- On negative prices, remove the affine part before summing. Its
linear term integrates to zero. -/
private lemma mean_rem (hi : Integrable X P) (he : (∫ ω, X ω ∂P) = 0) (a : ℤ) :
    Integrable (fun ω => remainderAt a (X ω)) P ∧
    (∫ ω, remainderAt a (X ω) ∂P) = (∫ ω, max (X ω - a) 0 ∂P) - max (-(a:ℝ)) 0 := by
  have hj : Integrable (fun ω => max (X ω - a) 0) P :=
    (hi.sub (integrable_const (a:ℝ))).pos_part
  have hc : Integrable (fun _ : Ω => max (-(a:ℝ)) 0) P := integrable_const _
  have hd : Integrable (fun ω => if a < 0 then X ω else 0) P := by
    by_cases ha : a < 0
    · simp only [ite_eq_left ha]
      exact hi
    · simp only [ite_eq_right ha]
      exact integrable_const _
  have hz : (∫ ω, (if a < 0 then X ω else 0) ∂P) = 0 := by
    by_cases ha : a < 0
    · simp only [ite_eq_left ha]
      exact he
    · simp [ha]
  refine ⟨(hj.sub hc).sub hd,?_⟩
  have hp : Integrable (fun ω => max (X ω - a) 0 - max (-(a:ℝ)) 0) P := hj.sub hc
  simp only [remainderAt]
  rw [integral_sub hp hd, integral_sub hj hc, hz, sub_zero, integral_const,
    probReal_univ, one_smul]

/-- At an integer value x, twice the remainders sum to x²+x. Their
nonnegativity allows the exchange of sum and integral. -/
private lemma half_sum (hx : MemLp X 2 P) (he : (∫ ω, X ω ∂P) = 0)
    (hz : ∀ᵐ ω ∂P, ∃ x : ℤ, X ω = (x:ℝ)) :
    HasSum (fun a : ℤ => (∫ ω, max (X ω - a) 0 ∂P) - max (-(a:ℝ)) 0)
      ((∫ ω, X ω ^ 2 ∂P) / 2) := by
  let F := fun a ω => 2 * remainderAt a (X ω)
  let f := fun ω => X ω ^ 2 + X ω
  have hi := hx.integrable one_le_two
  have hF (a : ℤ) : Integrable (F a) P := (mean_rem hi he a).1.const_mul 2
  have hs : ∀ᵐ ω ∂P, HasSum (fun a => F a ω) (f ω) := by
    filter_upwards [hz] with ω hω
    obtain ⟨x,hx'⟩ := hω
    have hcurv (a : ℤ) : curvature 2 a = 2 := by unfold curvature; ring
    simpa only [AtPower, F, f, hcurv, hx'] using lattice_power even_two le_rfl x
  have hf : Integrable f P := hx.integrable_sq.add hi
  have hg : Integrable (fun ω => ∑' a, F a ω) P :=
    hf.congr (hs.mono fun _ hω => hω.tsum_eq.symm)
  have hw := hasSum_integral_of_dominated_convergence F
    (fun a => (hF a).aestronglyMeasurable)
    (fun a => Eventually.of_forall fun ω => le_of_eq (Real.norm_of_nonneg
      (mul_nonneg zero_le_two (remainder_nonneg a (X ω)))))
    (hs.mono fun _ hω => hω.summable) hg hs
  have hv : (∫ ω, f ω ∂P) = ∫ ω, X ω ^ 2 ∂P := by
    unfold f
    rw [integral_add hx.integrable_sq hi, he, add_zero]
  rw [hv] at hw
  refine (hw.div_const 2).congr_fun fun a => ?_
  simp only [F, integral_const_mul, (mean_rem hi he a).2]
  ring

/-- Apply the integer identity to 4X. Each hinge scales by four and the
second moment by sixteen. The price mesh therefore contributes a quarter. -/
lemma quarter_sum (hx : MemLp X 2 P) (he : (∫ ω, X ω ∂P) = 0)
    (hz : ∀ᵐ ω ∂P, ∃ x : ℤ, X ω = (x:ℝ) / 4) :
    HasSum (fun a : ℤ => ((∫ ω, max (X ω - (a:ℝ)/4) 0 ∂P) - max (-(a:ℝ)/4) 0) / 4)
      ((∫ ω, X ω ^ 2 ∂P) / 2) := by
  have h := half_sum (X := fun ω => 4 * X ω) (hx.const_mul 4)
    (by rw [integral_const_mul, he, mul_zero]) (by
      filter_upwards [hz] with ω hω
      obtain ⟨a,ha⟩ := hω
      exact ⟨a, by rw [ha]; ring⟩)
  have hs : (∫ ω, (4 * X ω) ^ 2 ∂P) / 2 / 16 = (∫ ω, X ω ^ 2 ∂P) / 2 := by
    simp only [mul_pow, integral_const_mul]
    ring
  have hh (x a : ℝ) : max (4 * x - a) 0 = 4 * max (x - a / 4) 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4), mul_zero]
    congr 1
    ring
  have ht := h.div_const 16
  rw [hs] at ht
  refine ht.congr_fun fun a => ?_
  have hc : max (-(a:ℝ)) 0 = 4 * max (-(a:ℝ)/4) 0 := by
    simpa only [mul_zero, zero_sub, neg_div] using hh 0 a
  simp only [hh, integral_const_mul, hc]
  ring

end TetrominoDeposition.Sh.Upright.Ties
