/-
Le Chen. T:line-variance. Poisson averaging at any physical time. Book, Chapters 5 and 12.
-/
module

public import TetrominoDeposition.LineVariance.CountLowerTarget
public import TetrominoDeposition.Ring.PoissonMoments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.LineVariance.CountLower

open Graphical TetrominoDeposition.Ring

/-- The same tangent estimate controls a discrete step and the count error. -/
lemma log_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.log (1 + 8 * x) / 32 - Real.log (1 + 8 * y) / 32 ≤ (x - y) / (4 + 32 * y) := by
  have ha : 0 < 1 + 8 * x := by positivity
  have hb : 0 < 1 + 8 * y := by positivity
  rw [← sub_div, ← Real.log_div ha.ne' hb.ne']
  refine (div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos (div_pos ha hb))
    (by norm_num : (0 : ℝ) ≤ 32)).trans_eq ?_
  field_simp
  ring

variable {L : ℕ}

lemma fits (hL : 9 ≤ L) (v : List (Letter L)) : Fits v := by
  have hw : ∀ g : Mark, Landing.width g ≤ 4 := by decide
  exact fun a _ => (hw a.2).trans_lt (by omega)

variable [NeZero L]

private lemma moments (hL : 9 ≤ L) (μ : Measure Mark) [IsProbabilityMeasure μ] (t : Time) :
    Integrable (countVariance L μ) (poissonMeasure (L * t)) ∧
      MemLp (expectedHeight L μ) 2 (poissonMeasure (L * t)) := by
  have hN : MemLp (fun n : ℕ => (n : ℝ)) 2 (poissonMeasure (L * t)) :=
    poisson_memLp measurable_id HasLaw.id
  have hb (n : ℕ) (u : Fin n → Letter L) :
      run (List.ofFn u) 0 0 ∈ Set.Icc (0 : ℝ) (4 * (n : ℝ)) := by
    have hw := fits hL (List.ofFn u)
    exact ⟨run_grows hw 0 0, by simpa only [List.length_ofFn] using run_bound hw 0⟩
  constructor
  · refine ((hN.const_mul 2).integrable_sq).mono'
      (measurable_of_countable _).aestronglyMeasurable (Eventually.of_forall fun n => ?_)
    unfold countVariance
    rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _)]
    refine (variance_le_sq_of_bounded (Eventually.of_forall (hb n))
      (measurable_of_countable _).aemeasurable).trans_eq ?_
    ring
  · refine hN.of_le_mul (c := 4) (measurable_of_countable _).aestronglyMeasurable
      (Eventually.of_forall fun n => ?_)
    unfold expectedHeight
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun u => (hb n u).1),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (integral_mono Integrable.of_finite (integrable_const _) fun u => (hb n u).2).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])

/-- Here Lt need not be an integer. The second moment of the centered
count divided by L is t/L, even for the zero-rate Poisson law. -/
private lemma deviation (t : Time) :
    let Q := poissonMeasure (L * t)
    let D := fun n : ℕ => |(n : ℝ) / L - (t : ℝ)|
    Integrable D Q ∧ (∫ n, D n ∂Q) ≤ Real.sqrt ((t : ℝ) / L) := by
  intro Q D
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have law : HasLaw id (poissonMeasure (L * t)) Q := HasLaw.id
  have hN : MemLp (fun n : ℕ => (n : ℝ)) 2 Q := poisson_memLp measurable_id law
  have hD : MemLp D 2 Q := by
    have hF : MemLp (fun n : ℕ => (n : ℝ) / L - (t : ℝ)) 2 Q := by
      simp only [div_eq_inv_mul]
      exact (hN.const_mul (L : ℝ)⁻¹).sub (memLp_const (t : ℝ))
    exact hF.abs
  have h2 : (∫ n, D n ^ 2 ∂Q) = (t : ℝ) / L := by
    have hv := poisson_variance measurable_id law
    rw [variance_eq_integral (poisson_memLp measurable_id law).aemeasurable,
      poisson_mean measurable_id law,
      NNReal.coe_mul, NNReal.coe_natCast] at hv
    simp only [id_eq] at hv
    calc
      _ = (∫ n : ℕ, ((n : ℝ) - L * (t : ℝ)) ^ 2 ∂Q) / (L : ℝ) ^ 2 := by
        rw [← integral_div]
        refine integral_congr_ae (Eventually.of_forall fun n => ?_)
        dsimp only [D]
        rw [sq_abs]
        field_simp
      _ = _ := by rw [hv]; field_simp
  have hv := variance_nonneg D Q
  rw [variance_eq_sub hD] at hv
  change 0 ≤ (∫ n, D n ^ 2 ∂Q) - (∫ n, D n ∂Q) ^ 2 at hv
  exact ⟨hD.integrable one_le_two, Real.le_sqrt_of_sq_le ((sub_nonneg.mp hv).trans_eq h2)⟩

/-- Average a lower affine bound in the count and its absolute deviation.
This avoids any need to interchange a logarithm and an expectation. -/
lemma poisson (hc : CountVarianceLower) : PoissonLower := by
  intro L _ hL μ _ t Q b
  obtain ⟨hi, hm⟩ := moments hL μ t
  let D := fun n : ℕ => |(n : ℝ) / L - (t : ℝ)|
  obtain ⟨hD, hd⟩ := deviation (L := L) t
  change Integrable D Q at hD
  have law : HasLaw id (poissonMeasure (L * t)) Q := HasLaw.id
  have hn : Integrable (fun n : ℕ => (n : ℝ)) Q :=
    (poisson_memLp measurable_id law).integrable one_le_two
  have he : (∫ n : ℕ, (n : ℝ) ∂Q) = (L : ℝ) * (t : ℝ) := by
    simpa only [id_eq, NNReal.coe_mul, NNReal.coe_natCast] using poisson_mean measurable_id law
  suffices h : b ≤ ∫ n, countVariance L μ n ∂Q from
    ⟨hi, hm, h, h.trans (le_add_of_nonneg_right (variance_nonneg _ _))⟩
  let c := Real.log (1 + 8 * (t : ℝ)) / 32
  calc
    b ≤ c - (∫ n, D n ∂Q) / 4 - (t : ℝ) / L :=
      sub_le_sub (sub_le_sub le_rfl (div_le_div_of_nonneg_right hd (by norm_num))) le_rfl
    _ = ∫ n, c - D n / 4 - (n : ℝ) / (L : ℝ) ^ 2 ∂Q := by
      rw [integral_sub ((integrable_const _).sub' (hD.div_const _)) (hn.div_const _),
        integral_sub (integrable_const _) (hD.div_const _), integral_const, probReal_univ,
        one_smul, integral_div, integral_div, he]
      have : 0 < (L : ℝ) := by positivity
      field_simp
    _ ≤ _ := by
      refine integral_mono (((integrable_const c).sub (hD.div_const _)).sub (hn.div_const _))
        hi fun n => le_trans (sub_le_sub ?_ le_rfl) (hc L hL μ n)
      have hy : 0 ≤ (n : ℝ) / L := by positivity
      have h := log_gap t.coe_nonneg hy
      rw [← mul_div_assoc] at h
      refine sub_le_comm.mp (h.trans ?_)
      unfold D
      rw [abs_sub_comm]
      exact div_le_div₀ (abs_nonneg _) (le_abs_self _) (by norm_num) (by linarith)

end TetrominoDeposition.LineVariance.CountLower
