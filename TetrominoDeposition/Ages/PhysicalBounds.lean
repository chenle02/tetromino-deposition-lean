/-
Le Chen. The derivative modulus and the upper speed gap on the physical band. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.PhysicalScale
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a γ C u v : ℝ}

lemma physicalGap_deriv_diff (hs : X.SpeedInput a γ C) (ha : 0 < a)
    (hu : |X.d*u| ≤ a) (hv : |X.d*v| ≤ a) :
    |deriv X.physicalGap u - deriv X.physicalGap v| ≤
      C * (X.α : ℝ)^(1+γ/2) * |u-v|^γ := by
  have hd : 0 < X.d := Real.sqrt_pos.mpr X.pos
  have h := (hs.2.2.2.2.2 (X.d*u) (by linarith only [ha,hu])).2 (X.d*v)
    (by linarith only [ha,hv])
  have he : X.d^γ = (X.α : ℝ)^(γ/2) := by
    rw [d, Real.sqrt_eq_rpow, ← Real.rpow_mul X.pos.le, show 1/2*γ = γ/2 by ring]
  rw [← mul_sub, abs_mul, abs_of_pos hd, Real.mul_rpow hd.le (abs_nonneg _), he] at h
  rw [(physicalGap_hasDerivAt hs ha hu).deriv, (physicalGap_hasDerivAt hs ha hv).deriv,
    ← mul_sub, abs_mul, abs_of_pos X.pos]
  refine (mul_le_mul_of_nonneg_left h X.pos.le).trans_eq ?_
  rw [Real.rpow_add X.pos, Real.rpow_one]
  ring

lemma physicalGap_deriv_le (hs : X.SpeedInput a γ C) (ha : 0 < a) (hu : |X.d*u| ≤ a) :
    |deriv X.physicalGap u| ≤ C * (X.α : ℝ)^(1+γ/2) * |u|^γ := by
  have h₀ : |X.d*0| ≤ a := by simpa using ha.le
  have h := physicalGap_deriv_diff hs ha hu h₀
  rwa [(physicalGap_hasDerivAt hs ha h₀).deriv, mul_zero, speed_deriv_zero hs, mul_zero,
    sub_zero, sub_zero] at h

/-- Along the whole interval between zero and u the derivative is bounded
by its modulus evaluated at distance |u|. -/
lemma physicalGap_le (hs : X.SpeedInput a γ C) (ha : 0 < a) (hγ : 0 < γ) (hC : 0 < C)
    (hu : |X.d*u| ≤ a) : X.physicalGap u ≤ C * (X.α : ℝ)^(1+γ/2) * |u|^(1+γ) := by
  let D := C * (X.α : ℝ)^(1+γ/2)
  let s := Icc (-|u|) |u|
  have hD : 0 ≤ D := mul_nonneg hC.le (Real.rpow_nonneg X.pos.le _)
  have hband (x : ℝ) (hx : x ∈ s) : |X.d*x| ≤ a := by
    rw [abs_mul] at hu ⊢
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg _)).trans hu
  have hf : ∀ x ∈ s, DifferentiableAt ℝ X.physicalGap x :=
    fun x hx => (physicalGap_hasDerivAt hs ha (hband x hx)).differentiableAt
  have hb : ∀ x ∈ s, ‖deriv X.physicalGap x‖ ≤ D * |u|^γ := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (physicalGap_deriv_le hs ha (hband x hx)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (abs_le.mpr hx) hγ.le) hD)
  have h₀ : (0:ℝ) ∈ s := abs_le.mp (by rw [abs_zero]; exact abs_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le hf hb (convex_Icc _ _) h₀
    (show u ∈ s from abs_le.mp le_rfl)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, show X.physicalGap 0 = 0 by simp [physicalGap],
    sub_zero, sub_zero] at h
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [Real.rpow_one_add' (abs_nonneg u) (add_pos zero_lt_one hγ).ne']
  unfold D
  ring

theorem physical_bounds (hs : X.SpeedInput a γ C) (ha : 0 < a) (hγ : 0 < γ) (hC : 0 < C) :
    X.PhysicalBounds a γ C := by
  refine ⟨X.physicalGap_scale, fun u hu => ?_⟩
  exact ⟨physicalGap_hasDerivAt hs ha hu, physicalGap_deriv_le hs ha hu,
    physicalGap_nonneg hs u, physicalGap_le hs ha hγ hC hu,
    fun _ hv => physicalGap_deriv_diff hs ha hu hv⟩

end TetrominoDeposition.Ages.Diagram
