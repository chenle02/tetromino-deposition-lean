/-
Le Chen. T4 of the short route, ninth part: the reflected first side. The best path is
unlikely to start along the left side when the parameter is below the best one.
-/
module

public import TetrominoDeposition.Goe.GeoTail.FirstSide
import Mathlib.Tactic

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Goe.GeoTail

variable {m n : ℕ}

/-- The laws of the slots without the bottom edges. -/
def bareLaw' (b : ℝ) : Slot m n → Measure ℕ :=
  Sum.elim (fun _ => Measure.dirac 0) (Sum.elim (fun _ => geo b) fun _ => geo (1 / 2))

/-- Without the bottom edges the law of the bottom edges does not matter. -/
lemma noBot_law {a b : ℝ} (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1) :
    (model m n a b (1 / 2)).map noBot = Measure.pi (bareLaw' b) := by
  let f : Slot m n → ℕ → ℕ := Sum.elim (fun _ _ => 0) (Sum.elim (fun _ => id) fun _ => id)
  have hf : (noBot : (Slot m n → ℕ) → Slot m n → ℕ) = fun x l => f l (x l) := by
    funext x l
    rcases l with l | l | l <;> rfl
  have key (l : Slot m n) : (geo (ratio a b (1 / 2) l)).map (f l) = bareLaw' b l := by
    rcases l with l | l | l
    · have := geo_prob ha.1.le ha.2
      change (geo a).map (fun _ => 0) = Measure.dirac 0
      rw [Measure.map_const, measure_univ, one_smul]
    · exact Measure.map_id
    · exact Measure.map_id
  have sf (l : Slot m n) : SigmaFinite ((geo (ratio a b (1 / 2) l)).map (f l)) := by
    rw [key]
    rcases l with l | l | l
    · change SigmaFinite (Measure.dirac 0); infer_instance
    · have := geo_prob hb.1.le hb.2
      change SigmaFinite (geo b); infer_instance
    · have := geo_prob (s := 1 / 2) (by norm_num) (by norm_num)
      change SigmaFinite (geo (1 / 2)); infer_instance
  rw [hf, model, Measure.pi_map_pi fun l => (measurable_of_countable (f l)).aemeasurable]
  exact congrArg Measure.pi (funext key)

/-- **The first side, reflected.** With the parameter x on the bottom and x + r on the left, the
square of the probability that the best path may start along the left side. -/
theorem left_first {x r : ℝ} (r0 : 0 ≤ r) (h0 : |x| ≤ 1 / 10) (h1 : |x + r| ≤ 1 / 10)
    (h2 : |x + 2 * r| ≤ 1 / 10) :
    mixedModel m n x (x + r) {ω | height (noLeft ω) (m + 1) (n + 1) ≤
        height (noBot ω) (m + 1) (n + 1)} ^ 2 ≤
      ENNReal.ofReal (Real.exp (pot (m + 1) (n + 1) x + pot (m + 1) (n + 1) (x + 2 * r) -
        2 * pot (m + 1) (n + 1) (x + r))) := by
  set P := mixedModel m n x (x + r) with hP
  set D : (Slot m n → ℕ) → ℕ := fun ω => height ω (m + 1) (n + 1)
  set H : (Slot m n → ℕ) → ℕ := fun ω => height (noBot ω) (m + 1) (n + 1)
  set f : (Slot m n → ℕ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (r / 2 * H ω))
  set g : (Slot m n → ℕ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (-(r / 2) * D ω))
  set A := {ω : Slot m n → ℕ | height (noLeft ω) (m + 1) (n + 1) ≤
    height (noBot ω) (m + 1) (n + 1)}
  have mA : MeasurableSet A := (to_countable A).measurableSet
  have on (ω : Slot m n → ℕ) (h : ω ∈ A) : f ω * g ω = 1 := by
    have : D ω = H ω := by
      change height ω _ _ = _
      rw [height_max]
      exact max_eq_right h
    simp only [f, g]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, this]
    simp
  have cs : P A ≤ (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
    calc P A = ∫⁻ ω in A, f ω * g ω ∂P := by
          rw [setLIntegral_congr_fun mA on]; simp
      _ ≤ ∫⁻ ω, f ω * g ω ∂P := setLIntegral_le_lintegral _ _
      _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
          (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
  have sq (c : ℝ) (k : ℕ) : ENNReal.ofReal (Real.exp (c / 2 * k)) ^ (2 : ℝ) =
      ENNReal.ofReal (Real.exp (c * k)) := by
    rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul]
    congr 2; ring
  have If : ∫⁻ ω, f ω ^ (2 : ℝ) ∂P ≤ ENNReal.ofReal (Real.exp
      (pot (m + 1) (n + 1) (x + 2 * r) - pot (m + 1) (n + 1) (x + r))) := by
    let F : (Slot m n → ℕ) → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (r * D ω))
    have mF : Measurable F := measurable_of_countable _
    have mN : Measurable (noBot : (Slot m n → ℕ) → Slot m n → ℕ) := measurable_of_countable _
    calc ∫⁻ ω, f ω ^ (2 : ℝ) ∂P = ∫⁻ ω, F (noBot ω) ∂P := lintegral_congr fun ω => sq r _
      _ = ∫⁻ ω, F (noBot ω) ∂mixedModel m n (x + 2 * r) (x + r) := by
          rw [← lintegral_map mF mN, ← lintegral_map mF mN, hP, mixedModel, mixedModel,
            noBot_law (labelRatio_mem h0) (keepRatio_mem h1),
            noBot_law (labelRatio_mem h2) (keepRatio_mem h1)]
      _ ≤ ∫⁻ ω, F ω ∂mixedModel m n (x + 2 * r) (x + r) := by
          refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) r0
          change height (noBot ω) (m + 1) (n + 1) ≤ height ω (m + 1) (n + 1)
          rw [height_max ω]
          exact le_max_right _ _
      _ = _ := by
          have := moment_pot (m := m) (n := n) h1 h2
          rw [show x + 2 * r - (x + r) = r by ring] at this
          exact this
  have Ig : ∫⁻ ω, g ω ^ (2 : ℝ) ∂P = ENNReal.ofReal (Real.exp
      (pot (m + 1) (n + 1) x - pot (m + 1) (n + 1) (x + r))) := by
    have := moment_pot (m := m) (n := n) h1 h0
    rw [show x - (x + r) = -r by ring] at this
    rw [← this]
    refine lintegral_congr fun ω => ?_
    simp only [g]
    rw [← neg_div, sq]
  calc P A ^ 2 ≤ ((∫⁻ ω, f ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) *
        (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left cs 2
    _ = (∫⁻ ω, f ω ^ (2 : ℝ) ∂P) * ∫⁻ ω, g ω ^ (2 : ℝ) ∂P := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num
    _ ≤ _ := mul_le_mul' If Ig.le
    _ = _ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring

end TetrominoDeposition.Goe.GeoTail
