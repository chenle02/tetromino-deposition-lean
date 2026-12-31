/-
Le Chen. The derivative at the end of the physical slope interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.PhysicalBounds
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω}
  {a γ M cap b x ξ q c C : ℝ}

lemma physicalGap_convex (hs : X.SpeedInput a γ M) (U : ℝ) :
    ConvexOn ℝ (Icc 0 U) X.physicalGap := by
  refine ⟨convex_Icc _ _,?_⟩
  intro x _ y _ s t h₁ h₂ he
  have h := hs.1.2 (mem_univ (X.d*x)) (mem_univ (X.d*y)) h₁ h₂ he
  simp only [smul_eq_mul,physicalGap_scale] at h ⊢
  rw [show X.d*(s*x+t*y) = s*(X.d*x)+t*(X.d*y) by ring]
  have hd : 0 ≤ X.d := Real.sqrt_nonneg _
  have h₀ := congrArg (fun z : ℝ => z * (X.d * X.speed 0)) he
  linarith only [mul_le_mul_of_nonneg_left h hd,h₀]

lemma physicalGap_band (X : Diagram Ω) (hc : 0 < cap)
    (hb : b ∈ Ioc (0:ℝ) 1) (hx : x ∈ Icc 0 (cap*b)) : |X.d*x| ≤ cap := by
  have hd : X.d ≤ 1 := Real.sqrt_le_one.mpr X.α.property.2
  have hd₀ : 0 ≤ X.d := Real.sqrt_nonneg _
  rw [abs_of_nonneg (mul_nonneg hd₀ hx.1)]
  exact (mul_le_of_le_one_left hx.1 hd).trans
    (hx.2.trans (mul_le_of_le_one_right hc.le hb.2))

/-- The lower speed gap controls the endpoint derivative by the
secant from zero. The coefficient is uniform in b. -/
lemma physicalGap_end (hs : X.SpeedInput a γ M) (hc : cap ∈ Ioo (0:ℝ) a)
    (hg : X.SpeedGap cap ξ q c C) (hb : b ∈ Ioc (0:ℝ) 1) :
    (X.d*c*(X.d*cap)^q/cap) * b^(q-1) ≤ deriv X.physicalGap (cap*b) := by
  have hd : 0 < X.d := Real.sqrt_pos.mpr X.pos
  have hu := mul_pos hc.1 hb.1
  have hm := X.physicalGap_band hc.1 hb (right_mem_Icc.mpr hu.le)
  have hf := physicalGap_hasDerivAt hs (hc.1.trans hc.2) (hm.trans hc.2.le)
  have hl := (physicalGap_convex hs _).slope_le_deriv (left_mem_Icc.mpr hu.le)
    (right_mem_Icc.mpr hu.le) hu hf.differentiableAt
  rw [slope_def_field,show X.physicalGap 0 = 0 by simp [physicalGap],sub_zero,sub_zero] at hl
  have hg' := hg.2 _ hm
  rw [abs_of_pos (mul_pos hd hu),← mul_assoc,Real.mul_rpow (mul_pos hd hc.1).le hb.1.le] at hg'
  refine le_trans ?_ hl
  rw [le_div_iff₀ hu, physicalGap_scale,← mul_assoc X.d cap b]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg' hd.le)
  rw [Real.rpow_sub_one hb.1.ne']
  have hc' := hc.1
  have hb' := hb.1
  exact le_of_eq (by field_simp)

end TetrominoDeposition.Ages.Diagram
