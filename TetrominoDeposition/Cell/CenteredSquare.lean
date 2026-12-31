/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.SquareLayer

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

lemma move_square (ht : powerTail P X q π S) (hq : 8 ≤ q) (hπ : 0 < π) (hs : 0 < S)
    (hx : AEMeasurable X P) (A : Set Ω) (ha : 0 < P.real A) (hb : |b| ≤ 2*S) :
    IntegrableOn (fun ω => (X ω-b)^2) A P ∧
      (∫ ω in A, (X ω-b)^2 ∂P) ≤ 12*S^2*effectiveMass π q (P.real A) := by
  obtain ⟨hi,he⟩ := square_mass ht hq hπ hs hx A ha
  have hd : Integrable (fun ω => 2*X ω^2 + 8*S^2) (P.restrict A) :=
    (hi.integrable.const_mul 2).add (integrable_const _)
  have hh (ω : Ω) : (X ω-b)^2 ≤ 2*X ω^2 + 8*S^2 := by
    have hb' := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hb'
    nlinarith [sq_nonneg (X ω+b)]
  have hf : Integrable (fun ω => (X ω-b)^2) (P.restrict A) := by
    apply hd.mono' (((hx.sub aemeasurable_const).pow_const 2).restrict.aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh ω
  refine ⟨hf,(integral_mono hf hd hh).trans ?_⟩
  rw [integral_add (hi.integrable.const_mul 2) (integrable_const _),integral_const_mul,
    setIntegral_const,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (mass_ge hπ ha.le hq) (sq_nonneg S)]

lemma any_square (ht : powerTail P X q π S) (hq : 8 ≤ q) (hπ : 0 < π) (hs : 0 < S)
    (hx : AEMeasurable X P) (hb : |b| ≤ 2*S) (A : Set Ω) :
    (∫ ω in A, (X ω-b)^2 ∂P) ≤ 12*S^2*effectiveMass π q (P.real A) := by
  rcases (measureReal_nonneg (μ:=P) (s:=A)).eq_or_lt with h|h
  · rw [Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm),
      integral_zero_measure]
    exact mul_nonneg (by positivity) (measureReal_nonneg.trans (mass_ge hπ measureReal_nonneg hq))
  exact (move_square ht hq hπ hs hx A h hb).2

end Chord

end TetrominoDeposition.Cell
