/-
Le Chen. The physical variance bound from the zero-slope sticky saving. Book, Chapters 14 and
15.
-/
module

public import TetrominoDeposition.Cell.IncrementSaveTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace IncrementSave

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A deterministic centering costs nothing in an upper bound on variance. -/
lemma fourth_bound {F : Ω → ℝ} {r : ℝ} (hm : MemLp F 4 P)
    (hb : (eLpNorm F 4 P).toReal ≤ r) : variance F P ≤ r^2 := by
  have h₂ : MemLp F 2 P := hm.mono_exponent (by norm_num)
  have he : (eLpNorm F 2 P).toReal = Real.sqrt (∫ ω, F ω ^ 2 ∂P) := by
    rw [h₂.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow]
    congr 1
    · refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp [Real.norm_eq_abs, sq_abs]
    · norm_num
  have hle : eLpNorm F 2 P ≤ eLpNorm F 4 P :=
    eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)
  have h := (ENNReal.toReal_mono hm.eLpNorm_ne_top hle).trans hb
  rw [he] at h
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hh
  exact (variance_le_expectation_sq hm.aestronglyMeasurable).trans hh

/-- At s = αt the deterministic drift and speed term disappear in the
variance, and the square of the height multiplier is α. -/
lemma rescale (X : Ages.Diagram Ω) (t : Time) :
    let s := (X.α : ℝ) * t
    let F := fun ω => X.score 0 s 0 0 ω - s * X.speed 0
    MemLp F 4 X.law →
      (X.α : ℝ) * variance (scoreFromZero X.N (marks ∘ X.B) .output 0 0 t) X.law =
        variance F X.law := by
  intro s F hm
  have ht : X.physical s = t := by
    rw [Ages.Diagram.physical, show s / (X.α : ℝ) = t from
      mul_div_cancel_left₀ _ X.pos.ne', Real.toNNReal_coe]
  have hw : X.slab 0 s = initialWindow t := by
    have hz : X.physical 0 = 0 := by simp [Ages.Diagram.physical]
    simp [Ages.Diagram.slab, moveWindow, initialWindow, ht, hz]
  let H := scoreFromZero X.N (marks ∘ X.B) .output 0 0 t
  have he : (fun ω => F ω + (s * X.speed 0 + X.drift * s)) = fun ω => X.d * H ω := by
    funext ω
    simp only [F, Ages.Diagram.score, hw, zero_div, H, scoreFromZero, Function.comp_apply]
    ring
  rw [← variance_add_const hm.aestronglyMeasurable (s * X.speed 0 + X.drift * s), he,
    variance_const_mul, Ages.Diagram.d, Real.sq_sqrt X.pos.le]

lemma factor {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (C γ : ℝ) :
    (C * (a*t) ^ (1/2 - γ : ℝ)) ^ 2 =
      a * (C^2 * a ^ (-(2*γ)) * t ^ (1 - 2*γ)) := by
  rw [mul_pow, sq ((a*t) ^ (1/2 - γ : ℝ)), ← Real.rpow_add (by positivity : 0 < a*t)]
  rw [show (1/2 - γ : ℝ) + (1/2 - γ) = 1 - 2*γ by ring, Real.mul_rpow ha.le ht.le,
    show a ^ (1 - 2*γ) = a * a ^ (-(2*γ)) by rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_one]]
  ring

end IncrementSave

universe u

/-- A saving for each fixed positive fraction, with the same constants
on every marked realization of that fraction. -/
theorem incrementSaveSupply : IncrementSaveSupply.{u} := by
  intro α hα saving
  obtain ⟨γ, C, hγ, hC, hs⟩ := saving
  refine ⟨2*γ, C^2 * (α : ℝ) ^ (-(2*γ)), 1 / (α : ℝ), by positivity, by positivity, ?_⟩
  intro Ω _ P _ N B clocks t ht
  let X : Ages.Diagram Ω := ⟨α, hα, P, inferInstance, N, B, clocks⟩
  have htime : 1 ≤ (α : ℝ) * t := (div_le_iff₀' hα).mp ht
  obtain ⟨hm, hb⟩ := hs Ω X rfl ((α : ℝ) * t) htime
  apply le_of_mul_le_mul_left _ hα
  exact (IncrementSave.rescale X t hm).le.trans
    ((IncrementSave.fourth_bound hm hb).trans_eq (IncrementSave.factor hα ((by positivity : 0 < 1 / (α : ℝ)).trans_le ht) C γ))

end TetrominoDeposition.Cell
