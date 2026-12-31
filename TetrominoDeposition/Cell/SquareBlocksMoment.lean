/-
Le Chen. Moments of the flat height and of the error of confinement. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SquareBlocksRisk
public import TetrominoDeposition.Cell.SquareBlocksIndep
public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Cell.DirectionExp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter

namespace TetrominoDeposition.Cell.SquareBlocksProof

open Graphical Endgame

universe u

/-- A power is at most a multiple of an exponential. -/
lemma power_exp {a b c x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c) (hx : 0 ≤ x) (p : ℕ) :
    (a + b * x) ^ p ≤ (a + b / c) ^ p * (p.factorial * Real.exp 1) * Real.exp (c * x) := by
  have h1 : a + b * x ≤ (a + b / c) * (1 + c * x) := by
    have : (a + b / c) * (1 + c * x) = a + b * x + (a * (c * x) + b / c) := by
      field_simp; ring
    rw [this]
    have : 0 ≤ a * (c * x) + b / c := by positivity
    linarith
  have h2 : (1 + c * x) ^ p ≤ p.factorial * Real.exp (1 + c * x) := by
    have := Real.pow_div_factorial_le_exp (1 + c * x) (by positivity) p
    rw [div_le_iff₀ (by positivity)] at this
    exact this.trans_eq (mul_comm _ _)
  calc _ ≤ ((a + b / c) * (1 + c * x)) ^ p := pow_le_pow_left₀ (by positivity) h1 p
    _ = (a + b / c) ^ p * (1 + c * x) ^ p := mul_pow _ _ _
    _ ≤ (a + b / c) ^ p * (p.factorial * Real.exp (1 + c * x)) := by gcongr
    _ = _ := by rw [Real.exp_add]; ring

/-- All moments of the flat height at an integer time are at most powers of it. -/
lemma height_moment {α : unitInterval} {v B : ℝ → ℝ} {v₀ t₀ C c : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hB : PhysicalScaleProps v B) (hT : HeightTail.{u} α v₀ B t₀ C c) (p : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {N : Ω → Counts} {M : Ω → Bits}, MarkedClocks α P N M →
      ∀ S : ℕ, 1 ≤ S → t₀ ≤ S → ∀ y : ℤ,
        Integrable (fun ω => |Endgame.height (N ω) (M ω) (S:Time) y 0| ^ p) P ∧
        (∫ ω, |Endgame.height (N ω) (M ω) (S:Time) y 0| ^ p ∂P) ≤ A * (S:ℝ) ^ p := by
  obtain ⟨hpos, -, -, -, -, hratio⟩ := hB
  have b0 := hpos 1 one_pos
  set D := (|v₀| + B 1 / (c/2)) ^ p * (p.factorial * Real.exp 1) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨D * (C + Real.exp c + 1), by positivity, ?_⟩
  intro Ω _ P _ N M hm S hS ht y
  have S1 : (1:ℝ) ≤ S := by exact_mod_cast hS
  have S0 : (0:ℝ) < S := by linarith
  have hBS := hpos S S0
  have eS : (((S:ℕ):Time):ℝ) = S := by simp
  have hBb : B S ≤ B 1 * S := by
    have h1 := (div_le_iff₀ b0).mp (hratio 1 S one_pos S1)
    have h2 : Real.sqrt ((S:ℝ)/1) ≤ S := by
      rw [div_one]; exact Real.sqrt_le_iff.mpr ⟨S0.le, by nlinarith⟩
    calc _ ≤ Real.sqrt ((S:ℝ)/1) * B 1 := h1
      _ ≤ S * B 1 := by gcongr
      _ = _ := mul_comm _ _
  let H := fun ω => Endgame.height (N ω) (M ω) (S:Time) y 0
  have mH : AEMeasurable H P :=
    ((FixedVariance.site_integrable hm (S:Time) y).1.congr
      (FixedVariance.site_eq hm (S:Time) y).symm).aemeasurable
  let X := fun ω => |H ω - S * v₀| / B S
  have mX : AEMeasurable X P := ((mH.sub_const _).norm).div_const _
  obtain ⟨i1, h1⟩ := Direction.exp_moment (X := X) hC hc mX (fun ω => by positivity) fun z hz => by
    have h := hT Ω P N M hm (S:Time) (by rw [eS]; exact ht) (S:Time) le_rfl y z hz
    rw [eS] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    ext ω
    exact lt_div_iff₀ hBS
  have hle : ∀ ω, |H ω| ^ p ≤ D * (S:ℝ) ^ p * Real.exp (c/2 * X ω) := fun ω => by
    have hX : 0 ≤ X ω := by positivity
    have h2 : |H ω| ≤ S * (|v₀| + B 1 * X ω) := by
      have h3 : |H ω - S * v₀| = B S * X ω := by
        simp only [X]; field_simp
      have h4 : |H ω| ≤ |H ω - S * v₀| + |S * v₀| := by
        simpa using abs_add_le (H ω - S * v₀) (S * v₀)
      rw [h3, abs_mul, abs_of_pos S0] at h4
      nlinarith [mul_le_mul_of_nonneg_right hBb hX]
    calc _ ≤ (S * (|v₀| + B 1 * X ω)) ^ p := pow_le_pow_left₀ (abs_nonneg _) h2 p
      _ = (S:ℝ) ^ p * (|v₀| + B 1 * X ω) ^ p := mul_pow _ _ _
      _ ≤ (S:ℝ) ^ p * (D * Real.exp (c/2 * X ω)) := by
        gcongr
        exact power_exp (abs_nonneg _) b0.le (by positivity) hX p
      _ = _ := by ring
  have iR := i1.const_mul (D * (S:ℝ) ^ p)
  have i2 : Integrable (fun ω => |H ω| ^ p) P :=
    iR.mono' ((mH.norm.pow_const p).aestronglyMeasurable) (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (by positivity)]; exact hle ω)
  refine ⟨i2, (integral_mono i2 iR hle).trans ?_⟩
  rw [integral_const_mul]
  calc _ ≤ D * (S:ℝ) ^ p * (C + Real.exp c + 1) := by gcongr
    _ = _ := by ring

/-- An error that is dominated by H and vanishes off a rare event. -/
lemma rare_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H L : Ω → ℝ} {p : ℕ} {R e : ℝ} (hp : p ≠ 0) (hR : 0 < R) (he : 0 < e)
    (mH : AEMeasurable H P) (mL : AEMeasurable L P)
    (hb : ∀ᵐ ω ∂P, 0 ≤ L ω ∧ L ω ≤ H ω)
    (i : Integrable (fun ω => |H ω| ^ (2*p)) P) (hi : (∫ ω, |H ω| ^ (2*p) ∂P) ≤ R)
    (hP : P.real {ω | H ω ≠ L ω} ≤ e ^ 2 / R) :
    Integrable (fun ω => |H ω - L ω| ^ p) P ∧ (∫ ω, |H ω - L ω| ^ p ∂P) ≤ e := by
  classical
  set F := {ω | H ω ≠ L ω} with hF
  have mF : NullMeasurableSet F P := (nullMeasurableSet_eq_fun mH mL).compl
  have iF : Integrable (F.indicator fun _ => (1:ℝ)) P :=
    (integrable_const (1:ℝ)).indicator₀ mF
  have iR := (i.const_mul (e/R)).add (iF.const_mul (R/e))
  have hle : ∀ᵐ ω ∂P, |H ω - L ω| ^ p ≤
      1/2 * (e/R * |H ω| ^ (2*p) + R/e * F.indicator (fun _ => (1:ℝ)) ω) := by
    filter_upwards [hb] with ω h
    by_cases hω : ω ∈ F
    · rw [indicator_of_mem hω, mul_one]
      have h1 : |H ω - L ω| ≤ |H ω| := by
        rw [abs_of_nonneg (by linarith [h.2]), abs_of_nonneg (h.1.trans h.2)]; linarith [h.1]
      refine (pow_le_pow_left₀ (abs_nonneg _) h1 p).trans ?_
      rw [show |H ω| ^ (2*p) = (|H ω| ^ p) ^ 2 by rw [← pow_mul, mul_comm]]
      set a := |H ω| ^ p
      have h2 : 0 ≤ (e * a - R) ^ 2 / (e * R) := by positivity
      have h3 : (e * a - R) ^ 2 / (e * R) = e/R * a ^ 2 + R/e - 2 * a := by field_simp; ring
      linarith
    · have : H ω = L ω := by simpa [hF] using hω
      rw [this, sub_self, abs_zero, zero_pow hp, indicator_of_notMem hω, mul_zero, add_zero]
      positivity
  have iR' := iR.const_mul (1/2)
  have i2 : Integrable (fun ω => |H ω - L ω| ^ p) P :=
    iR'.mono' (((mH.sub mL).norm.pow_const p).aestronglyMeasurable) (hle.mono fun ω h => by
      rw [Real.norm_of_nonneg (by positivity)]; exact h)
  refine ⟨i2, (integral_mono_ae i2 iR' hle).trans ?_⟩
  have e1 : (∫ ω, 1/2 * (e/R * |H ω| ^ (2*p) + R/e * F.indicator (fun _ => (1:ℝ)) ω) ∂P) =
      1/2 * (e/R * (∫ ω, |H ω| ^ (2*p) ∂P) + R/e * P.real F) := by
    rw [integral_const_mul]
    congr 1
    refine (integral_add (i.const_mul (e/R)) (iF.const_mul (R/e))).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_indicator₀ mF, setIntegral_const,
      smul_eq_mul, mul_one]
  refine e1.trans_le ?_
  have h1 : e/R * (∫ ω, |H ω| ^ (2*p) ∂P) ≤ e := by
    calc _ ≤ e/R * R := by gcongr
      _ = e := by field_simp
  have h2 : R/e * P.real F ≤ e := by
    calc _ ≤ R/e * (e ^ 2 / R) := by gcongr
      _ = e := by field_simp
  linarith

end TetrominoDeposition.Cell.SquareBlocksProof
