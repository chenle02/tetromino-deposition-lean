/-
Le Chen. A power bound on symmetric second differences of a convex function gives an ambient
derivative with a Hölder bound. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SpeedInputCell
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
noncomputable section

open Set Filter Topology

namespace TetrominoDeposition.Ages.SpeedInputProof

variable {g : ℝ → ℝ} {B γ r₀ : ℝ}

/-- The one-sided derivatives lie between the two neighbouring secants. -/
lemma one_sided (hg : ConvexOn ℝ univ g) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    (g u - g (u-r)) / r ≤ derivWithin g (Iio u) u ∧
      derivWithin g (Ioi u) u ≤ (g (u+r) - g u) / r := by
  have h1 := hg.slope_le_leftDeriv_of_mem_interior (x := u-r) (y := u) (mem_univ _)
    (by simp) (by linarith)
  have h2 := hg.rightDeriv_le_slope_of_mem_interior (x := u) (y := u+r) (by simp) (mem_univ _)
    (by linarith)
  rw [slope_def_field] at h1 h2
  rw [sub_sub_cancel] at h1
  rw [add_sub_cancel_left] at h2
  exact ⟨h1, h2⟩

lemma differentiable_of_bend (hg : ConvexOn ℝ univ g) (hγ : 0 < γ) (hr₀ : 0 < r₀) {u : ℝ}
    (h : ∀ r, 0 < r → r ≤ r₀ → bend g r u ≤ r^γ * r) : DifferentiableAt ℝ g u := by
  have hle := hg.leftDeriv_le_rightDeriv_of_mem_interior (x := u) (by simp)
  have hge : derivWithin g (Ioi u) u ≤ derivWithin g (Iio u) u := by
    have ht : Tendsto (fun r : ℝ => derivWithin g (Iio u) u + r^γ) (𝓝[>] 0)
        (𝓝 (derivWithin g (Iio u) u + 0)) := by
      refine tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds ?_)
      simpa [Real.zero_rpow hγ.ne'] using
        (Real.continuousAt_rpow_const (0:ℝ) γ (Or.inr hγ.le)).tendsto
    rw [add_zero] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioc_mem_nhdsGT hr₀] with r hr
    obtain ⟨h1, h2⟩ := one_sided hg u hr.1
    have h3 := h r hr.1 hr.2
    have h4 : (g (u+r) - g u) / r - (g u - g (u-r)) / r ≤ r^γ := by
      rw [← sub_div, div_le_iff₀ hr.1]
      simp only [bend] at h3
      linarith
    linarith
  have hl := hg.hasDerivWithinAt_leftDeriv_of_mem_interior (x := u) (by simp)
  have hR := hg.hasDerivWithinAt_rightDeriv_of_mem_interior (x := u) (by simp)
  rw [le_antisymm hge hle] at hR
  exact (hasDerivAt_iff_tendsto_slope_left_right.2
    ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).1 hl,
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hR⟩).differentiableAt

/-- The derivative is Hölder on the band where the second differences are small. -/
lemma holder_of_bend (hg : ConvexOn ℝ univ g) (hL : ∀ u v, |g u - g v| ≤ |u - v|)
    (hγ : 0 < γ) (hr₀ : 0 < r₀)
    (h : ∀ u, |u| ≤ B → ∀ r, 0 < r → r ≤ r₀ → bend g r u ≤ r^γ * r) :
    ∀ u, |u| ≤ B → DifferentiableAt ℝ g u ∧
      ∀ v, |v| ≤ B → |deriv g u - deriv g v| ≤ (2 + 2 / r₀^γ) * |u - v|^γ := by
  have hd : ∀ u, |u| ≤ B → DifferentiableAt ℝ g u := fun u hu =>
    differentiable_of_bend hg hγ hr₀ (h u hu)
  have hside : ∀ u, |u| ≤ B → ∀ r, 0 < r →
      (g u - g (u-r)) / r ≤ deriv g u ∧ deriv g u ≤ (g (u+r) - g u) / r := fun u hu r hr => by
    have h1 := one_sided hg u hr
    have h2 := (hd u hu).hasDerivAt
    rwa [(h2.hasDerivWithinAt (s := Iio u)).derivWithin (uniqueDiffWithinAt_Iio u),
      (h2.hasDerivWithinAt (s := Ioi u)).derivWithin (uniqueDiffWithinAt_Ioi u)] at h1
  have hp : 0 < r₀^γ := Real.rpow_pos_of_pos hr₀ _
  have key : ∀ u v, |u| ≤ B → |v| ≤ B → u < v →
      |deriv g u - deriv g v| ≤ (2 + 2 / r₀^γ) * |u - v|^γ := by
    intro u v hu hv huv
    have hr : 0 < v - u := by linarith
    rw [abs_sub_comm u v, abs_of_pos hr]
    set r := v - u with hrd
    have hrp : 0 < r^γ := Real.rpow_pos_of_pos hr _
    obtain ⟨a1, a2⟩ := hside u hu r hr
    obtain ⟨b1, b2⟩ := hside v hv r hr
    rw [show v - r = u by rw [hrd]; ring] at b1
    rw [show u + r = v by rw [hrd]; ring] at a2
    have hmono : deriv g u ≤ deriv g v := a2.trans b1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases le_or_gt r r₀ with hle | hlt
    · have c1 := h u hu r hr hle
      have c2 := h v hv r hr hle
      simp only [bend] at c1 c2
      rw [show u + r = v by rw [hrd]; ring] at c1
      rw [show v - r = u by rw [hrd]; ring] at c2
      have e : deriv g v - deriv g u ≤ 2 * r^γ := by
        have : (g (v+r) - g v) / r - (g u - g (u-r)) / r ≤ 2 * r^γ := by
          rw [← sub_div, div_le_iff₀ hr]; linarith
        linarith
      have : 0 ≤ 2 / r₀^γ * r^γ := by positivity
      linarith
    · have c1 := (abs_le.1 (hL (v+r) v)).2
      have c2 := (abs_le.1 (hL (u-r) u)).2
      rw [add_sub_cancel_left, abs_of_pos hr] at c1
      rw [show u - r - u = -r by ring, abs_neg, abs_of_pos hr] at c2
      have e1 : (g (v+r) - g v) / r ≤ 1 := by rw [div_le_iff₀ hr]; linarith
      have e2 : -1 ≤ (g u - g (u-r)) / r := by rw [le_div_iff₀ hr]; linarith
      have e3 : r₀^γ ≤ r^γ := Real.rpow_le_rpow hr₀.le hlt.le hγ.le
      have e4 : 2 ≤ 2 / r₀^γ * r^γ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hp]; linarith
      linarith
  refine fun u hu => ⟨hd u hu, fun v hv => ?_⟩
  rcases lt_trichotomy u v with h1 | rfl | h1
  · exact key u v hu hv h1
  · simp [Real.zero_rpow hγ.ne']
  · rw [abs_sub_comm (deriv g u), abs_sub_comm u v]
    exact key v u hv hu h1

end TetrominoDeposition.Ages.SpeedInputProof
