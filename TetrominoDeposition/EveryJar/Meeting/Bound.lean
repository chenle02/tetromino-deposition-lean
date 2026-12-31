/-
Le Chen. T:line-variance (c), L:jar-meeting. Book, Chapter 13. Combine the five
contributions.
-/
module

public import TetrominoDeposition.EveryJar.Meeting.Upper
public import TetrominoDeposition.EveryJar.Meeting.Lower

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical Cell Cell.Retention

universe u

lemma estimate {Ω : Type u} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} {M : Ω → Marks}
    {μ : Measure Mark} [IsProbabilityMeasure μ] (hi : Inputs μ P N M)
    (h₁ : JarAncestry.{u}) (h₂ : JarCandidates.{u}) (h₃ : JarStoppedComparison.{u})
    (h₄ : JarRepeats.{u}) (t : Time) (d : ℕ) (a : ℝ) {B η A : ℝ}
    (hA : 0 < A) (hshort : P.real (shortFrequentTime μ N M t 0) ≤ A * Real.exp (-(t:ℝ)/4))
    (hb : 0 ≤ B) (hη : P.real {ω | (jarValue (N ω) (M ω) true t 0 : ℝ) ∉ Icc a (a+B)} ≤ η)
    (δ : unitInterval) (hs : (δ:ℝ) * t = gainRate * (1+B)) :
    3/4 * P.real {ω | jarAncestor (N ω) (M ω) true t 0 ≠ jarAncestor (N ω) (M ω) true t d} ≤
      A * Real.exp (-(t:ℝ)/4) + ((d:ℝ) * (192 * (δ:ℝ)^2 * t) + (η + 4*η)) := by
  obtain ⟨R⟩ := has_reader h₁.2.2.1 t
  have lo := R.lower h₁.2.2.2 h₂.2.2.2.1 h₄.1 h₁.2.1 hi d hb hs
  have up := R.upper h₁.2.2.2 h₂ h₃.2.2.2 h₄.2.2 hi δ d a B
  have he : 0 ≤ η := measureReal_nonneg.trans hη
  have bound {S : Set Ω} {b : ℝ} (h : P.real S ≤ b) : P S ≤ ENNReal.ofReal b :=
    (ofReal_measureReal (measure_ne_top P S)).symm.trans_le (ENNReal.ofReal_le_ofReal h)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/4), ofReal_measureReal,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add he (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ENNReal.ofReal_natCast, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_ofNat]
  exact lo.trans (add_le_add (bound hshort) (up.trans
    (add_le_add le_rfl (add_le_add (bound hη) (mul_le_mul_of_nonneg_left (bound hη) (bot_le))))))

/-- No atom-mass parameter enters the constant. The prefactor A is
chosen once by C5, before the law and the realization. -/
theorem of_inputs (h₁ : JarAncestry.{u}) (h₂ : JarCandidates.{u})
    (h₃ : JarStoppedComparison.{u}) (h₄ : JarRepeats.{u}) (h₅ : JarTimeBound.{u}) :
    JarMeeting.{u} := by
  obtain ⟨A,hA,hf⟩ := h₅.2
  refine ⟨coeff A, coeff_pos hA, ?_⟩
  intro μ _ Ω _ P _ N M hi t ht d hd a B η hb hη
  exact absorb hA ht (by exact_mod_cast hd) hb (measureReal_nonneg.trans hη)
    measureReal_le_one (estimate hi h₁ h₂ h₃ h₄ t d a hA (hf μ Ω P N M hi t 0).2 hb hη)

end TetrominoDeposition.EveryJar.Meeting
