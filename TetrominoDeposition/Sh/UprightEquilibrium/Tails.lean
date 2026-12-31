/- Le Chen. I2, L:sh-i2. Adapted from Sh/AnchorRayTails for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Tails.Lower

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail

open Graphical Cell

theorem tails_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {g : ℝ → ℝ} {b ν η B : ℝ} (F : Facts g P N b ν η B) :
    Tails P N b ν η := by
  obtain ⟨A,M,T₁,hA,hM,hT₁,up⟩ := upper_tail F
  obtain ⟨K,T₂,hK,hT₂,lo⟩ := lower_tail F
  have hM0 : 0 < M := by linarith
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp A + 2,min (1 / M) (Real.log 2 / K),max T₁ T₂,by positivity,by positivity,
    hT₁.trans (le_max_left _ _),fun T hT s hs => ?_⟩
  have hD := F.scale_pos (hT₁.trans ((le_max_left _ _).trans hT))
  intro D g'
  rw [show g' = g from F.eq]
  have hD0 : 0 < D := by linarith
  refine ⟨fun m z hz => ?_,fun z hz => ?_⟩
  · have := up T ((le_max_left _ _).trans hT) s hs m (z * D)
    have k := (measureReal_def P _).trans_le
      (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le this)
    refine (measureReal_mono ?_).trans (k.trans ?_)
    · rintro ω ⟨a,y,ha,h₁,h₂,cs,x,v,hp,h⟩
      have : D ≤ M * D := le_mul_of_one_le_left hD0.le (by linarith)
      exact ⟨y,⟨h₁,h₂.trans (by linarith)⟩,a,ha,x,v,⟨cs,hp⟩,h⟩
    · change Real.exp (A - z * D / (M * D)) ≤ _
      rw [mul_div_mul_right _ _ hD0.ne', sub_eq_add_neg, Real.exp_add]
      refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr (neg_le_neg ?_)) (Real.exp_pos _).le
        (by positivity)
      calc _ ≤ 1 / M * z := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ = _ := by ring
  · have := lo T ((le_max_right _ _).trans hT) s hs 0 (z * D)
    have k := (measureReal_def P _).trans_le
      (ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le this)
    refine (measureReal_mono ?_).trans (k.trans ?_)
    · intro ω h
      have h : field N s b 0 ω - s * g b < -(z * D) := h
      change field N s (b + 0) 0 ω - s * (g b + ν * 0) ≤ -(z * D)
      rw [add_zero, mul_zero, add_zero]
      exact h.le
    · change Real.exp (Real.log 2 * (1 - z * D / (K * D))) ≤ _
      rw [mul_div_mul_right _ _ hD0.ne',
        show Real.log 2 * (1 - z / K) = Real.log 2 + -(Real.log 2 / K * z) by ring, Real.exp_add,
        Real.exp_log (by norm_num)]
      refine mul_le_mul (by linarith [Real.exp_pos A]) (Real.exp_le_exp.mpr (neg_le_neg ?_))
        (Real.exp_pos _).le (by positivity)
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)

end TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail

namespace TetrominoDeposition.Sh.Upright.Equilibrium

/-- Both tails of the anchor score on an affine piece, from E1. -/
theorem barRayTails.{u} : BarRayTails.{u} := by
  intro hg Ω _ P _ N h l r b ν η hp
  obtain ⟨_,F⟩ := Rays.Tail.facts h hg hp
  exact Rays.Tail.tails_of F

end TetrominoDeposition.Sh.Upright.Equilibrium
