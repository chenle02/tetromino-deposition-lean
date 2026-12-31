/- Le Chen. I2, L:sh-i2. Adapted from Sh/Rays/Tails/Facts for move reward 3/4. -/
module

public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Tails.Growth
public import TetrominoDeposition.Sh.UprightEquilibrium.Rays.Tails.Moments

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail

open Graphical Cell

open Mix.ZeroTails (Growth scale_ge scale_one abs_int)
universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {g : ℝ → ℝ} {b ν θ : ℝ}

/-! ### Facts on one affine piece -/

/-- The centred score at the slope b+θ, on an affine piece of slope ν. -/
def centred (g : ℝ → ℝ) (b ν θ : ℝ) (n : Counts) (y : ℤ) (t : Time) : ℝ :=
  score (3/4) n full y (initialWindow t) .output (b + θ) - t * (g b + ν * θ)

/-- What is used of the function g and of the scale. -/
structure Facts (g : ℝ → ℝ) (P : Measure Ω) (N : Ω → Counts) (b ν η B : ℝ) :
    Prop where
  clocks : Clocks P N
  eq : Growth.speed P N = g
  ints : ∀ t u i, Integrable (field N t u i) P
  pos : 0 < η
  small : η ≤ 1
  growth : Growth B (scoreMean P N b)
  size : ∀ T : ℝ, 1 ≤ T → ∀ t : Time, t ≤ T → ∀ θ, |θ| ≤ η → ∀ y,
    ∫ ω, |centred g b ν θ (N ω) y t| ∂P ≤ 12 * scale P N b T

theorem facts {η l r : ℝ} (h : Clocks P N) (hg : Data.{u})
    (hp : Mix.ZeroRays.Piece (Growth.speed P N) l r b ν η) :
    ∃ B, Facts (Growth.speed P N) P N b ν η B := by
  obtain ⟨B,grow⟩ := growth h hg b
  obtain ⟨g',shape⟩ := hg.2.1
  obtain ⟨e,hi',hm,-⟩ := shape Ω P N h
  rw [← e] at hm
  refine ⟨B,h,rfl,hi',hp.pos,hp.small,grow,fun T hT t ht θ hθ y => ?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp hθ
  have e₁ : Growth.speed P N (b + θ) = Growth.speed P N b + ν * θ := by
    rw [hp.line (b + θ) ⟨by linarith [hp.left],by linarith [hp.right]⟩]; ring
  have e₂ : Growth.speed P N (b - θ) = Growth.speed P N b - ν * θ := by
    rw [hp.line (b - θ) ⟨by linarith [hp.left],by linarith [hp.right]⟩]; ring
  have near := near_size h hi' hm e₁ e₂ y t
  rw [e₁] at near
  have sc := scale_ge grow hT t.2 ht
  have em : scoreMean P N b t = ∫ ω, |field N t b 0 ω - t * Growth.speed P N b| ∂P := by
    simp [scoreMean]
  rw [NNReal.val_eq_coe, em] at sc
  refine near.trans ?_
  change _ ≤ 12 * Speed.horizonScale (scoreMean P N b) T
  linarith

variable {η B : ℝ}

omit [IsProbabilityMeasure P] in
lemma Facts.scale_pos (F : Facts g P N b ν η B) {T : ℝ} (hT : 1 ≤ T) :
    1 ≤ scale P N b T := scale_one F.growth hT

/-- Markov's inequality for the centred score. -/
lemma Facts.markov (F : Facts g P N b ν η B) {T : ℝ} (hT : 1 ≤ T) {t : Time} (ht : t ≤ T)
    (hθ : |θ| ≤ η) (y : ℤ) {c : ℝ} (hc : 0 < c) :
    P {ω | c ≤ |centred g b ν θ (N ω) y t|} ≤
      ENNReal.ofReal (12 * scale P N b T / c) := by
  have i : Integrable (fun ω => |centred g b ν θ (N ω) y t|) P :=
    abs_int (F.ints _ _ _) _
  have := (mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω => abs_nonneg _) i c).trans
    (F.size T hT t ht θ hθ y)
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hc]; linarith)

end TetrominoDeposition.Sh.Upright.Equilibrium.Rays.Tail
