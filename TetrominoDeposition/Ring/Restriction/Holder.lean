/-
Le Chen. The fourth norm of a difference that vanishes off a small event. Book, Chapter 17
(Cauchy–Schwarz on the event of a change).
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Ring.Restriction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A difference 0 ≤ D ≤ |Y| + X that vanishes off E has fourth norm at most
(‖X‖₈ + ‖Y‖₈) P(E)^{1/8}. -/
lemma fourth_norm {D X Y : Ω → ℝ} {E : Set Ω} (mD : Measurable D)
    (hD : ∀ ω, 0 ≤ D ω) (hle : ∀ ω, D ω ≤ |Y ω| + X ω) (hX : ∀ ω, 0 ≤ X ω)
    (hE : ∀ ω, D ω ≠ 0 → ω ∈ E) (iX : MemLp X 8 P) (iY : MemLp Y 8 P) :
    MemLp D 4 P ∧ lpNorm D 4 P ≤ (lpNorm X 8 P + lpNorm Y 8 P) * (P.real E)^((1:ℝ)/8) := by
  have aD := mD.aestronglyMeasurable (μ := P)
  have nD : ∀ ω, ‖D ω‖ ≤ ‖|Y ω| + X ω‖ := fun ω => by
    rw [Real.norm_of_nonneg (hD ω), Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (hX ω))]
    exact hle ω
  have iS : MemLp (fun ω => |Y ω| + X ω) 8 P := by
    have h := iY.norm.add iX
    simp only [Real.norm_eq_abs] at h
    exact h
  have i8 : MemLp D 8 P := iS.of_le aD (Filter.Eventually.of_forall nD)
  refine ⟨i8.mono_exponent (by norm_num),?_⟩
  -- the eighth norm
  have h8 : eLpNorm D 8 P ≤ eLpNorm X 8 P + eLpNorm Y 8 P := by
    refine (eLpNorm_mono aD nD).trans ?_
    have := eLpNorm_add_le (μ := P) (p := 8) (f := fun ω => |Y ω|) (g := X) (by norm_num)
    rw [add_comm (eLpNorm X 8 P)]
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
    · rfl
    · congr 1
      simpa [Real.norm_eq_abs] using eLpNorm_norm (p := 8) Y iY.aestronglyMeasurable
  -- the restriction to E
  have hsupp : Function.support D ⊆ E := fun ω h => hE ω h
  have h4 : eLpNorm D 4 P ≤ eLpNorm D 8 P * P E ^ ((1:ℝ)/8) := by
    rw [← eLpNorm_restrict_eq_of_support_subset aD hsupp]
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := P.restrict E) (p := 4) (q := 8)
      (by norm_num) aD.restrict).trans ?_
    rw [Measure.restrict_apply_univ]
    have e : (1 / (4:ℝ≥0∞).toReal - 1 / (8:ℝ≥0∞).toReal) = (1:ℝ)/8 := by norm_num
    rw [e]
    exact mul_le_mul_left (eLpNorm_mono_measure D Measure.restrict_le_self) _
  have fX := iX.eLpNorm_ne_top
  have fY := iY.eLpNorm_ne_top
  have fE : P E ^ ((1:ℝ)/8) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top P E)
  have total := h4.trans (mul_le_mul_left h8 _)
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨fX,fY⟩) fE) total
  rw [ENNReal.toReal_mul, ENNReal.toReal_add fX fY, ← ENNReal.toReal_rpow] at this
  exact this

omit [IsProbabilityMeasure P] in
/-- Markov at a real exponent q ≥ 1, in real form. -/
lemma markov_real {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {q : ℝ} (hq : 1 ≤ q)
    (iX : MemLp X (ENNReal.ofReal q) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ X ω} ≤ (lpNorm X (ENNReal.ofReal q) P / ε)^q := by
  have hq0 : (0:ℝ) < q := by linarith
  have hp0 : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  have hpq : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have h := mul_meas_ge_le_pow_eLpNorm' (μ := P) hp0 ENNReal.ofReal_ne_top (f := X)
    (ENNReal.ofReal ε)
  rw [hpq] at h
  have sub : {ω | ε ≤ X ω} ⊆ {ω | ENNReal.ofReal ε ≤ ‖X ω‖ₑ} := fun ω hω => by
    simp only [mem_ofPred_eq] at hω ⊢
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hX ω)]
    exact ENNReal.ofReal_le_ofReal hω
  have h' : ENNReal.ofReal ε ^ q * P {ω | ε ≤ X ω} ≤ eLpNorm X (ENNReal.ofReal q) P ^ q :=
    le_trans (by gcongr) h
  have fin : eLpNorm X (ENNReal.ofReal q) P ^ q ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hq0.le iX.eLpNorm_ne_top
  have r := ENNReal.toReal_mono fin h'
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hε.le] at r
  have hεq : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  rw [lpNorm, Real.div_rpow ENNReal.toReal_nonneg hε.le, le_div_iff₀ hεq, mul_comm]
  exact r

end TetrominoDeposition.Ring.Restriction
