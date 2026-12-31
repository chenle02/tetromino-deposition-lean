/-
Le Chen. One full steering level with counts fixed before reading any clocks. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Ages.SteerRepeat
public import TetrominoDeposition.Ages.SteerGrid
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

variable {u a B δ m R k K s D w z : ℝ}

lemma steer_level (h : LineInput.{v}) (hk : X.KernelInput) (ha : 0 ≤ a)
    (hs : 0 ≤ s) (hc : 0 < k) (hw : 0 < w) (hz : 1 ≤ z)
    (hg : X.TwoStarts k K u s D w) (hp : X.Aim u a B δ m 0 R) (n : ℕ) :
    ∃ b : ℝ, ∀ x : ℤ, |(x:ℝ)-b| ≤ k*n*w/2 →
      X.law.real (X.failure 0 (a+n*s) u (B+n*(z*D)) x 0) ≤
        δ + (n*K*Real.exp (-k*z) + ((K*w)^2+n*(tailMomentConstant k K*w)^2)/R^2) := by
  obtain ⟨f,g,hf,hg,_,hlo,hhi,hf',hg'⟩ := hg
  let y := ∫ v, (f (X.record s v):ℝ) ∂X.law
  let t := ∫ v, (g (X.record s v):ℝ) ∂X.law
  have he : (∫ ω, ((g (X.record s ω):ℝ) - f (X.record s ω)) ∂X.law) = t-y :=
    integral_sub hg'.1 hf'.1
  have hl : k*w ≤ t-y := hlo.trans_eq he
  have hu : t-y ≤ K*w := he.symm.trans_le hhi
  refine ⟨m+n*((y+t)/2),fun x hx => ?_⟩
  rw [← sub_sub] at hx
  obtain ⟨j,hj,he'⟩ := steer_grid hc hw hl hu n hx
  rw [sub_sub] at he'
  have hq := hp.split h hk ha hs hf hg hf' hg' hc hw hz hj x
  rw [← add_assoc, mul_assoc (n:ℝ) K]
  refine hq.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add ?_ le_rfl)
    (sq_nonneg _)))
  simpa only [sq_abs] using! pow_le_pow_left₀ (abs_nonneg _) he' 2

end Diagram

end TetrominoDeposition.Ages
