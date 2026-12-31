/-
Le Chen. A common physical tilt gives one normalization for every block length. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.RealMeanBound
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {t : Time} {h k v₀ b C η : ℝ} {v : ℝ → ℝ}

/-- The mean is bounded by one at every age, without any limiting step. -/
lemma scaled_mean (hm : MarkedClocks α P N M)
    (hv : velocity P N (marks ∘ M) = v) (ht : 0 < (t:ℝ)) (hk : 0 < kappa v h) :
    (∫ ω, scaled N M (v 0) h (kappa v h) t 0 ω ∂P) ≤ 1 := by
  have hu := mean_below_speed (cell_inputs hm) .output h 0 t
  unfold velocity at hv
  rw [hv] at hu
  unfold scaled
  rw [integral_div,integral_sub (fromZero_int (cell_inputs hm) .output h 0 t)
    (integrable_const _), integral_const, probReal_univ, one_smul,
    div_le_iff₀ (mul_pos ht hk), kappa]
  linarith only [hu]

/-- Changing normalization can only decrease the absolute score. -/
lemma scaled_moment (hm : MarkedClocks α P N M)
    (hb : 0 < h * b^2) (hle : h * b^2 ≤ (t:ℝ) * k) (hc : 0 < C)
    (hi : MemLp (tilted N M v₀ h b t 0) 2 P)
    (h2 : (∫ ω, (tilted N M v₀ h b t 0 ω)^2 ∂P) ≤ C^2) :
    let X := scaled N M v₀ h k t 0
    MemLp X 2 P ∧ (∫ ω, X ω ^ 2 ∂P) ≤ C^2 ∧ -C ≤ ∫ ω, X ω ∂P := by
  intro X
  have ht := hb.trans_le hle
  have hdom (ω : Ω) : |X ω| ≤ |tilted N M v₀ h b t 0 ω| := by
    dsimp only [X,scaled,tilted]
    rw [abs_div,abs_div,abs_of_pos ht,abs_of_pos hb]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hb hle
  have hx : MemLp X 2 P := hi.abs.mono' (scaled_int hm v₀ h k t 0).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs,Pi.abs_apply] using hdom ω)
  have hsq : (∫ ω, X ω ^ 2 ∂P) ≤ C^2 := by
    refine le_trans (integral_mono hx.integrable_sq hi.integrable_sq fun ω => ?_) h2
    exact sq_le_sq.mpr (hdom ω)
  have hvar := variance_nonneg X P
  rw [variance_eq_sub hx, sub_nonneg] at hvar
  have hmean := (sq_le_sq.mp (hvar.trans hsq))
  rw [abs_of_pos hc] at hmean
  exact ⟨hx,hsq,(abs_le.mp hmean).1⟩

/-- Pay the small deterministic error due to the scale ratio only once. -/
lemma tilted_overrun (hm : MarkedClocks α P N M) (hη : 0 < η) (hη' : η ≤ 1)
    (hb : 0 < h * b ^ 2) (hle : h * b^2 ≤ (t:ℝ) * k)
    (hup : (t:ℝ) * k ≤ (1 + η) * (h * b ^ 2)) :
    (∫ ω, max (tilted N M v₀ h b t 0 ω - 1) 0 ∂P) ≤
    2 * (∫ ω, max (scaled N M v₀ h k t 0 ω - 1) 0 ∂P) + η := by
  let X := scaled N M v₀ h k t 0
  let A := tilted N M v₀ h b t 0
  have hi : Integrable (fun ω => max (X ω - 1) 0) P :=
    ((scaled_int hm v₀ h k t 0).sub (integrable_const 1)).sup (integrable_const 0)
  have hj : Integrable (fun ω => max (A ω - 1) 0) P :=
    ((tilted_int hm v₀ h b t 0).sub (integrable_const 1)).sup (integrable_const 0)
  have hc := hi.const_mul (2:ℝ)
  refine le_trans (integral_mono hj (hc.add (integrable_const η)) fun ω => ?_) ?_
  · let R := ((t:ℝ) * k) / (h * b^2)
    have hr : 1 ≤ R := (one_le_div hb).mpr hle
    have hr' : R ≤ 1 + η := (div_le_iff₀ hb).mpr hup
    have he : A ω = R * X ω := by
      have ht := hb.trans_le hle
      dsimp only [A,X,R,tilted,scaled]
      rw [div_mul_eq_mul_div, mul_div_cancel₀ _ ht.ne']
    change max (A ω - 1) 0 ≤ 2 * max (X ω - 1) 0 + η
    rw [he]
    have hm₀ := le_max_right (X ω - 1) 0
    have hm₁ := le_max_left (X ω - 1) 0
    apply max_le
    · linarith only [mul_le_mul_of_nonneg_left hm₁ (show 0 ≤ R by linarith),
        mul_le_mul_of_nonneg_right (show R ≤ 2 by linarith) hm₀,hr']
    · positivity
  · simp only [Pi.add_apply]
    rw [integral_add hc (integrable_const η), integral_const_mul,integral_const,
      probReal_univ,one_smul]

end TetrominoDeposition.Cell.PhysicalExcess
