/- Le Chen. The scale D(T) from E1. Use the concentration tail above its cutoff, at a
common normalization for all times up to σ. -/
module

public import TetrominoDeposition.Sh.AnchorRaysTarget
public import TetrominoDeposition.Mix.ZeroTails.Scale
public import TetrominoDeposition.Cell.DirectionExp

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Rays.Tail

open Graphical Cell

open Mix.ZeroTails (Growth root_log)

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts}

lemma integrate_tail {X : Ω → ℝ} {C c R : ℝ} (hC : 0 < C) (hc : 0 < c) (hR : 0 < R)
    (hn : ∀ ω, 0 ≤ X ω) (hi : Integrable X P)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z * R < X ω} ≤ C * Real.exp (-(c*z))) :
    (∫ ω, X ω ∂P) ≤ ((C + Real.exp c + 1) / (c/2)) * R := by
  let Y := fun ω => X ω / R
  have iY : Integrable Y P := hi.div_const _
  obtain ⟨iE,hE⟩ := Direction.exp_moment hC hc iY.aemeasurable
    (fun ω => div_nonneg (hn ω) hR.le) (fun z hz => by
      simp only [Y,lt_div_iff₀ hR]
      exact ht z hz)
  have he := (integral_mono (iY.const_mul (c/2)) iE
    (fun ω => le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))).trans hE
  rw [integral_const_mul, show (∫ ω, Y ω ∂P) = (∫ ω, X ω ∂P) / R from integral_div _ _] at he
  rwa [← div_le_iff₀ hR,le_div_iff₀ (by positivity),mul_comm]

lemma growth (h : Clocks P N) (hg : AnchorGrowth.{u}) (b : ℝ) :
    ∃ B, Growth B (scoreMean P N b) := by
  obtain ⟨C,c,hC,hc,tail⟩ := hg.2.2 |b| (abs_nonneg b)
  obtain ⟨_,shape⟩ := hg.2.1
  obtain ⟨K,hK,root⟩ := root_log
  let A := (C + Real.exp c + 1) / (c/2)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A * ((2*C + 2) * K), fun s hs => ⟨integral_nonneg fun ω => abs_nonneg _,
    fun σ hσ hsσ => ?_⟩⟩
  let t := s.toNNReal
  have et : (t : ℝ) = s := Real.coe_toNNReal s hs
  have ht : (t : ℝ) ≤ σ := et.le.trans hsσ
  let r := √(σ * Real.log (2 + σ))
  let R := (2*C + 2) * r
  have hσ0 : 0 < σ := by linarith
  have hl : 1 ≤ Real.log (2 + σ) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three]
  have hr : σ ≤ r^2 := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    exact le_mul_of_one_le_right hσ0.le hl
  have hr1 : 1 ≤ r := by nlinarith [show 0 ≤ r from Real.sqrt_nonneg _]
  have hR : 0 < R := by unfold R; positivity
  have hrR : 2*r ≤ R := by unfold R; nlinarith
  have hd : √((1+(t:ℝ)) * Real.log (2+t)) ≤ 2*r := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    calc _ ≤ (2*σ) * Real.log (2+σ) := by
          have : 0 ≤ Real.log (2+t) := Real.log_nonneg (by linarith [t.2])
          gcongr; linarith
      _ = 2 * r^2 := by unfold r; rw [Real.sq_sqrt (by positivity)]; ring
      _ ≤ _ := by nlinarith
  have i := (shape Ω P N h).2.1 t b 0
  have key := integrate_tail hC hc hR (fun _ => abs_nonneg _)
    (i.sub (integrable_const ((t : ℝ) * anchorSpeed P N b))).abs
  have bound : (∫ ω, |anchorScore N t b 0 ω - t * anchorSpeed P N b| ∂P) ≤ A * R := by
    refine key fun z hz => ?_
    have hx : R ≤ z * R := le_mul_of_one_le_left hR.le hz
    have hd' : C * √((1+(t:ℝ)) * Real.log (2+t)) ≤ z * R := by
      refine (mul_le_mul_of_nonneg_left hd hC.le).trans (le_trans ?_ hx)
      unfold R
      nlinarith
    refine ((tail Ω P N h b le_rfl t).2.2 0 _ hd').trans ?_
    have hm : z ≤ min ((z*R)^2 / (1+(t:ℝ))) (z*R) := by
      refine le_min ((le_div_iff₀ (by positivity)).mpr ?_)
        (le_mul_of_one_le_right (by linarith) (by linarith))
      rw [mul_pow]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    gcongr
  unfold scoreMean
  rw [et] at bound
  refine bound.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (root σ hσ) (by positivity)) hA.le

end TetrominoDeposition.Sh.Rays.Tail
