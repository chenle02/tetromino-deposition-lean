/-
Le Chen. Move the origin of the increments in V1 and convert the L^q bound into a
q-th moment. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Duration.GradientShift
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Cell.SpatialOscillationTarget
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Sh.Duration

open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}

/-- The moment constant is the q-th power of the norm constant. -/
lemma norm_to_moment {X : Ω → ℝ} {q k r : ℝ} (hq : 0 < q) (hk : 0 ≤ k)
    (hr : 0 ≤ r) (hx : MemLp X (ENNReal.ofReal q) P)
    (hu : lpNorm X (ENNReal.ofReal q) P ≤ k * r) :
    Endgame.Moment P X q (k^q) r := by
  have he := (ENNReal.ofReal_pos.mpr hq).ne'
  refine ⟨hx.aestronglyMeasurable.aemeasurable, ?_, ?_⟩
  · simpa only [ENNReal.toReal_ofReal hq.le, Real.norm_eq_abs] using
      hx.integrable_norm_rpow he ENNReal.ofReal_ne_top
  · have hn : 0 ≤ ∫ ω, ‖X ω‖ ^ q ∂P :=
      integral_nonneg fun ω => Real.rpow_nonneg (norm_nonneg _) _
    have h := Real.rpow_le_rpow lpNorm_nonneg hu hq.le
    rw [lpNorm_eq_integral_norm_rpow_toReal he ENNReal.ofReal_ne_top
      hx.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le,
      Real.rpow_inv_rpow hn hq.ne', Real.mul_rpow hk hr] at h
    simpa only [Real.norm_eq_abs] using h

variable [IsProbabilityMeasure P] {N : Ω → Counts} {K : ℝ → ℝ}

/-- Read V1 on the clocks translated by y. Both scores are on this
one translated field. -/
lemma increment_moment (hK : ∀ q : ℝ, 1 ≤ q → 0 < K q) (h : AnchorFlatMoments.{u} K)
    (hN : Clocks P N) (t : Time) (ht : 0 < t) (q : ℝ) (hq : 1 ≤ q)
    (y : ℤ) (m : ℕ) (hm : 1 ≤ m) :
    let X := fun ω => anchorScore N t 0 (y + m) ω - anchorScore N t 0 y ω
    MemLp X (ENNReal.ofReal q) P ∧ Endgame.Moment P X q ((K q)^q) (Real.sqrt m) := by
  intro X
  let M := fun ω => shift y (N ω)
  have hM : Clocks P M := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hN
    have hs : Measurable (shift y : Counts → Counts) :=
      Measurable.of_eval fun j => measurable_pi_apply (j+y)
    exact ⟨hs.comp h₁,h₂.mono fun ω hw j => hw (j+y),
      h₃.precomp (g := fun j => j+y) (fun _ _ => add_right_cancel),
      fun j => h₄ (j+y),fun j => h₅ (j+y)⟩
  let Y := fun ω => anchorScore M t 0 m ω - anchorScore M t 0 0 ω
  have he : Y =ᵐ[P] X := by
    filter_upwards [(depth_and_good hN).2,(depth_and_good hM).2] with ω ho hs
    have hl (j : ℤ) : anchorScore M t 0 j ω = anchorScore N t 0 (j+y) ω :=
      (run_eq_score hs t j).symm.trans
        ((run_translate ho t 0 y j).trans (run_eq_score ho t (j+y)))
    simp only [Y, X, hl, zero_add, add_comm (m : ℤ) y]
  obtain ⟨hi,hu⟩ := h q hq m hm Ω P M hM t ht
  have hx : MemLp X (ENNReal.ofReal q) P := (memLp_congr_ae he).mp hi
  refine ⟨hx,norm_to_moment (one_pos.trans_le hq) (hK q hq).le (Real.sqrt_nonneg _) hx ?_⟩
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae he, toReal_eLpNorm]
  exact hu

/-- The left anchor relative to the right anchor of column zero. -/
lemma off_axis (hK : ∀ q : ℝ, 1 ≤ q → 0 < K q) (h : AnchorFlatMoments.{u} K)
    (hN : Clocks P N) (t : Time) (ht : 0 < t) :
    let F := anchorScore N t 0 0
    let G := anchorScore N t 0 (-1)
    MemLp (fun ω => G ω - F ω) 2 P ∧ (∫ ω, (G ω - F ω)^2 ∂P) ≤ K 2 ^ 2 := by
  intro F G
  have h₀ := increment_moment hK h hN t ht 2 (by norm_num) (-1) 1 le_rfl
  have h₁ : MemLp (fun ω => F ω - G ω) 2 P := by
    simpa only [Nat.cast_one, neg_add_cancel, ENNReal.ofReal_ofNat, F, G] using h₀.1
  refine ⟨?_, ?_⟩
  · rw [show (fun ω => G ω - F ω) = -(fun ω => F ω - G ω) by
      funext ω; rw [Pi.neg_apply, neg_sub]]
    exact h₁.neg
  · have h₂ : (∫ ω, (F ω - G ω)^2 ∂P) ≤ K 2 ^ 2 := by
      simpa only [Nat.cast_one, neg_add_cancel, Real.rpow_two, sq_abs,
        Real.sqrt_one, one_pow, mul_one, F, G] using h₀.2.2.2
    refine le_trans (le_of_eq ?_) h₂
    exact integral_congr_ae (ae_of_all _ fun ω => sub_sq_comm (G ω) (F ω))

end TetrominoDeposition.Sh.Duration
