/-
Le Chen. The edge chord, module 10: the separated covariance (Book, Chapter 14). Stop each
search on leaving the box of radius 4k + 4 around its output, with k of order r: off a chain
event of probability at most 1/(200 r) the profile is the truncated profile, and truncated
profiles at sites more than 8k + 8 apart are independent (RowCut). The covariance of two
clipped independent scores is zero; the clipping costs M⁴/L² by the moments (p = 80), and the chain
event costs L² times its probability. (departure A ≥ A₀).
-/
module

public import TetrominoDeposition.Cell.Edge.RowCut
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell.Edge

open Graphical Chord

/-! ### Elementary inequalities -/

section Real

variable {x y d L M i : ℝ}

lemma pow_le_of_big (hM : 0 < M) {j : ℕ} (hj : j ≤ pe) :
    |x| ^ j ≤ M ^ j + |x| ^ pe / M ^ (pe - j) := by
  rcases le_total |x| M with h | h
  · have h1 : |x| ^ j ≤ M ^ j := pow_le_pow_left₀ (abs_nonneg x) h j
    have h2 : 0 ≤ |x| ^ pe / M ^ (pe - j) := by positivity
    linarith
  · have e : |x| ^ pe = |x| ^ j * |x| ^ (pe - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    have h1 : |x| ^ j ≤ |x| ^ pe / M ^ (pe - j) := by
      rw [e, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM.le h _) (by positivity)
    have h2 : 0 ≤ M ^ j := by positivity
    linarith

lemma self_le_quart (hL : 0 < L) (h : L ≤ |x|) : |x| ≤ |x| ^ 4 / L ^ 3 := by
  rw [le_div_iff₀ (by positivity)]
  have : L ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ hL.le h 3
  calc |x| * L ^ 3 ≤ |x| * |x| ^ 3 := mul_le_mul_of_nonneg_left this (abs_nonneg x)
    _ = |x| ^ 4 := by ring

lemma abs_le_trunc (hL : 0 < L) : |x| ≤ L + |x| ^ 4 / L ^ 3 := by
  rcases le_total |x| L with h | h
  · have : 0 ≤ |x| ^ 4 / L ^ 3 := by positivity
    linarith
  · have := self_le_quart hL h
    linarith

lemma clip_err (hL : 0 < L) : |x - clipB L x| ≤ |x| ^ 4 / L ^ 3 := by
  rcases le_total |x| L with h | h
  · have hc : clipB L x = x := by
      have := abs_le.1 h
      unfold clipB
      rw [min_eq_left this.2, max_eq_right this.1]
    rw [hc, sub_self, abs_zero]
    positivity
  · refine le_trans ?_ (self_le_quart hL h)
    have hb := abs_le.1 (abs_clipB hL.le x)
    unfold clipB at hb ⊢
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h
      rw [min_eq_right h, max_eq_right (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg hx]
      linarith
    · rw [abs_of_nonpos hx] at h
      rw [min_eq_left (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith),
        abs_of_nonpos hx]
      linarith

lemma prod_dev (hL : 0 < L) (hi : i = 0 ∨ i = 1) (hd : |d| ≤ |x| ^ 4 / L ^ 3 + 2 * L * i) :
    |d * y| ≤ |x| ^ 4 / L ^ 2 + (|x| ^ 8 + |y| ^ 8) / (2 * L ^ 6) + 2 * |y| ^ 4 / L ^ 2 +
      2 * L ^ 2 * i := by
  have hy : |y| ≤ L + |y| ^ 4 / L ^ 3 := abs_le_trunc hL
  have hxy : |x| ^ 4 * |y| ^ 4 ≤ (|x| ^ 8 + |y| ^ 8) / 2 := by
    have := two_mul_le_add_sq (|x| ^ 4) (|y| ^ 4)
    have e1 : (|x| ^ 4) ^ 2 = |x| ^ 8 := by ring
    have e2 : (|y| ^ 4) ^ 2 = |y| ^ 8 := by ring
    rw [e1, e2] at this
    linarith
  have hx' : |x| ^ 4 / L ^ 3 * |y| ≤ |x| ^ 4 / L ^ 2 + (|x| ^ 8 + |y| ^ 8) / (2 * L ^ 6) := by
    calc |x| ^ 4 / L ^ 3 * |y| ≤ |x| ^ 4 / L ^ 3 * (L + |y| ^ 4 / L ^ 3) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = |x| ^ 4 / L ^ 2 + |x| ^ 4 * |y| ^ 4 / L ^ 6 := by field_simp
      _ ≤ |x| ^ 4 / L ^ 2 + (|x| ^ 8 + |y| ^ 8) / 2 / L ^ 6 := by gcongr
      _ = _ := by rw [div_div]
  have hi' : 2 * L * i * |y| ≤ 2 * |y| ^ 4 / L ^ 2 + 2 * L ^ 2 * i := by
    rcases hi with rfl | rfl
    · simp only [mul_zero, zero_mul, add_zero]
      positivity
    · calc 2 * L * 1 * |y| ≤ 2 * L * (L + |y| ^ 4 / L ^ 3) := by nlinarith
        _ = _ := by field_simp; ring
  rw [abs_mul]
  calc |d| * |y| ≤ (|x| ^ 4 / L ^ 3 + 2 * L * i) * |y| :=
        mul_le_mul_of_nonneg_right hd (abs_nonneg y)
    _ = |x| ^ 4 / L ^ 3 * |y| + 2 * L * i * |y| := by ring
    _ ≤ _ := by linarith

end Real

/-! ### The covariance of truncated scores -/

section Cov

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X Y A B : Ω → ℝ} {E F : Set Ω} {L M p : ℝ}

lemma mom_le (hM : 0 < M) (mX : Measurable X) (iX : Integrable (fun ω => |X ω| ^ pe) μ)
    (kX : ∫ ω, |X ω| ^ pe ∂μ ≤ 2 * M ^ pe) {j : ℕ} (hj : j ≤ pe) :
    Integrable (fun ω => |X ω| ^ j) μ ∧ ∫ ω, |X ω| ^ j ∂μ ≤ 3 * M ^ j := by
  have hb : ∀ ω, |X ω| ^ j ≤ M ^ j + |X ω| ^ pe / M ^ (pe - j) := fun ω => pow_le_of_big hM hj
  have ib : Integrable (fun ω => M ^ j + |X ω| ^ pe / M ^ (pe - j)) μ :=
    (integrable_const _).add (iX.div_const _)
  have ij : Integrable (fun ω => |X ω| ^ j) μ :=
    ib.mono' ((continuous_abs.measurable.comp mX).pow_const j).aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact hb ω)
  refine ⟨ij, ?_⟩
  have e : M ^ pe = M ^ j * M ^ (pe - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
  calc ∫ ω, |X ω| ^ j ∂μ ≤ ∫ ω, (M ^ j + |X ω| ^ pe / M ^ (pe - j)) ∂μ :=
        integral_mono ij ib hb
    _ = M ^ j + (∫ ω, |X ω| ^ pe ∂μ) / M ^ (pe - j) := by
      rw [integral_add (integrable_const _) (iX.div_const _), integral_div]
      simp
    _ ≤ M ^ j + 2 * M ^ pe / M ^ (pe - j) := by gcongr
    _ = 3 * M ^ j := by rw [e]; field_simp; ring

lemma memLp_of_mom (hM : 0 < M) (mX : Measurable X) (iX : Integrable (fun ω => |X ω| ^ pe) μ)
    (kX : ∫ ω, |X ω| ^ pe ∂μ ≤ 2 * M ^ pe) : MemLp X 2 μ := by
  refine (memLp_two_iff_integrable_sq mX.aestronglyMeasurable).2 ?_
  have h := (mom_le hM mX iX kX (j := 2) (by norm_num [pe])).1
  simpa only [sq_abs] using h

lemma abs_cov_le (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |covariance X Y μ| ≤ ∫ ω, |X ω * Y ω| ∂μ + (∫ ω, |X ω| ∂μ) * ∫ ω, |Y ω| ∂μ := by
  rw [covariance_eq_sub hX hY]
  have h1 : |∫ ω, (X * Y) ω ∂μ| ≤ ∫ ω, |X ω * Y ω| ∂μ := abs_integral_le_integral_abs
  have h2 : |∫ ω, X ω ∂μ| ≤ ∫ ω, |X ω| ∂μ := abs_integral_le_integral_abs
  have h3 : |∫ ω, Y ω ∂μ| ≤ ∫ ω, |Y ω| ∂μ := abs_integral_le_integral_abs
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _))

omit [MeasurableSpace Ω] in
lemma ind_cases (E : Set Ω) (ω : Ω) :
    E.indicator (fun _ => (1 : ℝ)) ω = 0 ∨ E.indicator (fun _ => (1 : ℝ)) ω = 1 := by
  unfold Set.indicator
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma int_dev (hE : MeasurableSet E) (iX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (iD : Integrable (fun ω => |X ω - A ω|) μ)
    (dX : ∀ᵐ ω ∂μ, |X ω - A ω| ≤ |X ω| ^ 4 / L ^ 3 + 2 * L * E.indicator (fun _ => 1) ω) :
    ∫ ω, |X ω - A ω| ∂μ ≤ (∫ ω, |X ω| ^ 4 ∂μ) / L ^ 3 + 2 * L * μ.real E := by
  have iI : Integrable (fun ω => E.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  calc ∫ ω, |X ω - A ω| ∂μ ≤ ∫ ω, (|X ω| ^ 4 / L ^ 3 + 2 * L * E.indicator (fun _ => 1) ω) ∂μ :=
        integral_mono_ae iD ((iX4.div_const _).add (iI.const_mul _)) dX
    _ = _ := by
      rw [integral_add (iX4.div_const _) (iI.const_mul _), integral_div, integral_const_mul,
        integral_indicator_const _ hE]
      simp

lemma int_prod (hL : 0 < L) (hE : MeasurableSet E) (iX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (iX8 : Integrable (fun ω => |X ω| ^ 8) μ) (iY4 : Integrable (fun ω => |Y ω| ^ 4) μ)
    (iY8 : Integrable (fun ω => |Y ω| ^ 8) μ)
    (iD : Integrable (fun ω => |(X ω - A ω) * Y ω|) μ)
    (dX : ∀ᵐ ω ∂μ, |X ω - A ω| ≤ |X ω| ^ 4 / L ^ 3 + 2 * L * E.indicator (fun _ => 1) ω) :
    ∫ ω, |(X ω - A ω) * Y ω| ∂μ ≤ (∫ ω, |X ω| ^ 4 ∂μ) / L ^ 2 +
      ((∫ ω, |X ω| ^ 8 ∂μ) + ∫ ω, |Y ω| ^ 8 ∂μ) / (2 * L ^ 6) +
      2 * (∫ ω, |Y ω| ^ 4 ∂μ) / L ^ 2 + 2 * L ^ 2 * μ.real E := by
  have iI : Integrable (fun ω => E.indicator (fun _ => (1 : ℝ)) ω) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have i1 := iX4.div_const (L ^ 2)
  have i2 := (iX8.add iY8).div_const (2 * L ^ 6)
  have i3 := (iY4.const_mul 2).div_const (L ^ 2)
  have i4 := iI.const_mul (2 * L ^ 2)
  calc ∫ ω, |(X ω - A ω) * Y ω| ∂μ ≤ ∫ ω, (|X ω| ^ 4 / L ^ 2 +
        (|X ω| ^ 8 + |Y ω| ^ 8) / (2 * L ^ 6) + 2 * |Y ω| ^ 4 / L ^ 2 +
        2 * L ^ 2 * E.indicator (fun _ => 1) ω) ∂μ := by
        refine integral_mono_ae iD (((i1.add i2).add i3).add i4) ?_
        filter_upwards [dX] with ω h
        exact prod_dev hL (ind_cases E ω) h
    _ = _ := by
      rw [integral_add, integral_add, integral_add]
      · simp only [integral_div, integral_const_mul]
        rw [integral_add iX8 iY8, integral_indicator_const _ hE]
        simp
      all_goals first | exact i1 | exact i2 | exact i3 | exact i4 | exact i1.add i2 |
        exact (i1.add i2).add i3

/-- The covariance of two centred scores, each within |X|⁴/L³ of a clipped score off an event,
when the clipped scores are independent. -/
theorem cov_trunc (hL : 0 < L) (hM : 0 < M) (mX : Measurable X) (mY : Measurable Y)
    (mA : Measurable A) (mB : Measurable B) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (iX : Integrable (fun ω => |X ω| ^ pe) μ) (iY : Integrable (fun ω => |Y ω| ^ pe) μ)
    (kX : ∫ ω, |X ω| ^ pe ∂μ ≤ 2 * M ^ pe) (kY : ∫ ω, |Y ω| ^ pe ∂μ ≤ 2 * M ^ pe)
    (hAB : IndepFun A B μ) (bA : ∀ ω, |A ω| ≤ L) (bB : ∀ ω, |B ω| ≤ L)
    (dX : ∀ᵐ ω ∂μ, |X ω - A ω| ≤ |X ω| ^ 4 / L ^ 3 + 2 * L * E.indicator (fun _ => 1) ω)
    (dY : ∀ᵐ ω ∂μ, |Y ω - B ω| ≤ |Y ω| ^ 4 / L ^ 3 + 2 * L * F.indicator (fun _ => 1) ω)
    (pE : μ.real E ≤ p) (pF : μ.real F ≤ p) :
    |covariance X Y μ| ≤ 15 * M ^ 4 / L ^ 2 + 3 * M ^ 8 / L ^ 6 + 9 * M ^ 5 / L ^ 3 +
      6 * L ^ 2 * p + 6 * M * L * p := by
  have p4 : (4 : ℕ) ≤ pe := by norm_num [pe]
  have p8 : (8 : ℕ) ≤ pe := by norm_num [pe]
  obtain ⟨iX4, kX4⟩ := mom_le hM mX iX kX p4
  obtain ⟨iX8, kX8⟩ := mom_le hM mX iX kX p8
  obtain ⟨iY1, kY1⟩ := mom_le hM mY iY kY (j := 1) (by norm_num [pe])
  obtain ⟨iY4, kY4⟩ := mom_le hM mY iY kY p4
  obtain ⟨iY8, kY8⟩ := mom_le hM mY iY kY p8
  have LX := memLp_of_mom hM mX iX kX
  have LY := memLp_of_mom hM mY iY kY
  have LA : MemLp A 2 μ := MemLp.of_bound mA.aestronglyMeasurable L
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact bA ω)
  have LB : MemLp B 2 μ := MemLp.of_bound mB.aestronglyMeasurable L
    (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact bB ω)
  have LDX := LX.sub LA
  have LDY := LY.sub LB
  have e1 : covariance X Y μ =
      covariance A B μ + covariance A (Y - B) μ + covariance (X - A) Y μ := by
    have hX' : X = A + (X - A) := by funext ω; simp
    have hY' : Y = B + (Y - B) := by funext ω; simp
    calc covariance X Y μ = covariance (A + (X - A)) Y μ := by rw [← hX']
      _ = covariance A Y μ + covariance (X - A) Y μ := covariance_add_left LA LDX LY
      _ = covariance A (B + (Y - B)) μ + covariance (X - A) Y μ := by rw [← hY']
      _ = _ := by rw [covariance_add_right LA LB LDY]
  have h0 : covariance A B μ = 0 := hAB.covariance_eq_zero LA LB
  -- the deviation of Y
  have iDY : Integrable (fun ω => |Y ω - B ω|) μ := (LDY.integrable one_le_two).abs
  have aDY : ∫ ω, |Y ω - B ω| ∂μ ≤ 3 * M ^ 4 / L ^ 3 + 2 * L * p := by
    refine (int_dev hF iY4 iDY dY).trans ?_
    have : (∫ ω, |Y ω| ^ 4 ∂μ) / L ^ 3 ≤ 3 * M ^ 4 / L ^ 3 := by gcongr
    nlinarith
  have aDX : ∫ ω, |X ω - A ω| ∂μ ≤ 3 * M ^ 4 / L ^ 3 + 2 * L * p := by
    refine (int_dev hE iX4 (LDX.integrable one_le_two).abs dX).trans ?_
    have : (∫ ω, |X ω| ^ 4 ∂μ) / L ^ 3 ≤ 3 * M ^ 4 / L ^ 3 := by gcongr
    nlinarith
  have nDY : 0 ≤ ∫ ω, |Y ω - B ω| ∂μ := integral_nonneg fun ω => abs_nonneg _
  have nDX : 0 ≤ ∫ ω, |X ω - A ω| ∂μ := integral_nonneg fun ω => abs_nonneg _
  -- the term with A
  have cA : |covariance A (Y - B) μ| ≤ 2 * L * (3 * M ^ 4 / L ^ 3 + 2 * L * p) := by
    refine (abs_cov_le LA LDY).trans ?_
    have t1 : ∫ ω, |A ω * (Y - B) ω| ∂μ ≤ L * ∫ ω, |Y ω - B ω| ∂μ := by
      rw [← integral_const_mul]
      refine integral_mono (LA.integrable_mul LDY).abs (iDY.const_mul L) fun ω => ?_
      simp only [Pi.sub_apply, abs_mul]
      exact mul_le_mul_of_nonneg_right (bA ω) (abs_nonneg _)
    have t2 : ∫ ω, |A ω| ∂μ ≤ L := by
      calc ∫ ω, |A ω| ∂μ ≤ ∫ _ω, L ∂μ :=
            integral_mono (LA.integrable one_le_two).abs (integrable_const L) bA
        _ = L := by simp
    have t3 : ∫ ω, |(Y - B) ω| ∂μ = ∫ ω, |Y ω - B ω| ∂μ := rfl
    rw [t3]
    nlinarith
  -- the term with X − A
  have cD : |covariance (X - A) Y μ| ≤ (9 * M ^ 4 / L ^ 2 + 3 * M ^ 8 / L ^ 6 + 2 * L ^ 2 * p) +
      (3 * M ^ 4 / L ^ 3 + 2 * L * p) * (3 * M) := by
    refine (abs_cov_le LDX LY).trans ?_
    have t1 := int_prod hL hE iX4 iX8 iY4 iY8 (LDX.integrable_mul LY).abs dX
    have t1' : ∫ ω, |(X - A) ω * Y ω| ∂μ ≤ 9 * M ^ 4 / L ^ 2 + 3 * M ^ 8 / L ^ 6 +
        2 * L ^ 2 * p := by
      refine t1.trans ?_
      have a1 : (∫ ω, |X ω| ^ 4 ∂μ) / L ^ 2 ≤ 3 * M ^ 4 / L ^ 2 := by gcongr
      have a2 : ((∫ ω, |X ω| ^ 8 ∂μ) + ∫ ω, |Y ω| ^ 8 ∂μ) / (2 * L ^ 6) ≤
          (3 * M ^ 8 + 3 * M ^ 8) / (2 * L ^ 6) := by gcongr
      have a3 : 2 * (∫ ω, |Y ω| ^ 4 ∂μ) / L ^ 2 ≤ 2 * (3 * M ^ 4) / L ^ 2 := by gcongr
      have a4 : 2 * L ^ 2 * μ.real E ≤ 2 * L ^ 2 * p := by gcongr
      have e2 : (3 * M ^ 8 + 3 * M ^ 8) / (2 * L ^ 6) = 3 * M ^ 8 / L ^ 6 := by
        field_simp; ring
      have e3 : 3 * M ^ 4 / L ^ 2 + 2 * (3 * M ^ 4) / L ^ 2 = 9 * M ^ 4 / L ^ 2 := by ring
      linarith
    have t2 : ∫ ω, |(X - A) ω| ∂μ = ∫ ω, |X ω - A ω| ∂μ := rfl
    rw [t2]
    have hY1 : ∫ ω, |Y ω| ∂μ ≤ 3 * M := by simpa using kY1
    have hp : 0 ≤ p := le_trans measureReal_nonneg pE
    have := mul_le_mul aDX hY1 (integral_nonneg fun ω => abs_nonneg _)
      (add_nonneg (by positivity) (mul_nonneg (by positivity) hp))
    linarith
  have f1 : 2 * L * (3 * M ^ 4 / L ^ 3 + 2 * L * p) = 6 * M ^ 4 / L ^ 2 + 4 * L ^ 2 * p := by
    field_simp; ring
  have f2 : (3 * M ^ 4 / L ^ 3 + 2 * L * p) * (3 * M) = 9 * M ^ 5 / L ^ 3 + 6 * M * L * p := by
    field_simp; ring
  rw [e1, h0, zero_add]
  calc |covariance A (Y - B) μ + covariance (X - A) Y μ| ≤
        |covariance A (Y - B) μ| + |covariance (X - A) Y μ| := abs_add_le _ _
    _ ≤ _ := by
      have e4 : 6 * M ^ 4 / L ^ 2 + 9 * M ^ 4 / L ^ 2 = 15 * M ^ 4 / L ^ 2 := by ring
      linarith

end Cov

/-! ### The profile: moments and the chain event -/

section Profile

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma cprof_pow_int (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) (r : Time) (a : ℤ) :
    Integrable (fun f => |prof r a f - r * velocity ρ frames (marks ∘ flags) 0| ^ pe) ρ := by
  refine (flat_pow_int hcρ hα r a).congr ?_
  filter_upwards [film_ready hcρ] with f hf
  rw [prof_flat hf]

lemma cen_le_XY {d X Y : ℝ} (hX : d ≤ X) (hY : -d ≤ Y) : |d| ^ pe ≤ |X| ^ pe + |Y| ^ pe := by
  rcases le_total 0 d with h | h
  · have h1 : |d| ≤ |X| := by rw [abs_of_nonneg h]; exact hX.trans (le_abs_self X)
    have h2 := pow_le_pow_left₀ (abs_nonneg d) h1 pe
    have h3 : 0 ≤ |Y| ^ pe := by positivity
    linarith
  · have h1 : |d| ≤ |Y| := by rw [abs_of_nonpos h]; exact hY.trans (le_abs_self Y)
    have h2 := pow_le_pow_left₀ (abs_nonneg d) h1 pe
    have h3 : 0 ≤ |X| ^ pe := by positivity
    linarith

/-- The 80th moment of the centred profile at any site, for 1 ≤ r ≤ T (E:power-edge-size, by
translation from the site 0, where the deviation is at most X_r or Y_r). -/
lemma cprof_moment (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) {T : ℝ} {r : Time}
    (h1 : 1 ≤ (r:ℝ)) (hT : (r:ℝ) ≤ T) (a : ℤ) :
    ∫ f, |prof r a f - r * velocity ρ frames (marks ∘ flags) 0| ^ pe ∂ρ ≤
      2 * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ pe := by
  set v := velocity ρ frames (marks ∘ flags) 0
  have hΦ : Measurable fun g : ℤ → ℝ => |g 0 - r * v| ^ pe := by fun_prop
  have hs := prof_shift hcρ r a hΦ
  simp only [zero_add] at hs
  rw [hs]
  obtain ⟨hX, hY⟩ := pnorm_le_Mr hcρ hα h1 hT
  rw [Real.toNNReal_coe] at hX hY
  have mX := moment_le_of_pnorm_le hX
  have mY := moment_le_of_pnorm_le hY
  have iX := Xr_pow_int hcρ hα r
  have iY := Yr_pow_int hcρ hα r
  calc ∫ f, |prof r 0 f - r * v| ^ pe ∂ρ ≤
        ∫ f, (|Xr frames flags v r f| ^ pe + |Yr frames flags v r f| ^ pe) ∂ρ := by
        refine integral_mono_ae (cprof_pow_int hcρ hα r 0) (iX.add iY) ?_
        filter_upwards [film_ready hcρ] with f hf
        rw [prof_flat hf]
        refine cen_le_XY ?_ ?_
        · exact (le_max_left _ _).trans (Finset.le_sup'
            (fun y => max (flat frames flags r y f - r * v) 0) (zero_mem_sites r))
        · have e : Yr frames flags v r f = max (r * v - flat frames flags r 0 f) 0 := rfl
          rw [e]
          exact le_max_of_le_left (by linarith)
    _ = (∫ f, |Xr frames flags v r f| ^ pe ∂ρ) + ∫ f, |Yr frames flags v r f| ^ pe ∂ρ :=
        integral_add iX iY
    _ ≤ _ := by linarith

lemma chain_tail {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 200 * r ≤ n) :
    (24 * r) ^ n / n.factorial ≤ 1 / (200 * r) := by
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hf := Real.pow_div_factorial_le_exp (x := (n:ℝ)) hn0.le n
  have h0 : 0 ≤ 24 * r / n := by positivity
  have hx : 24 * r / n * Real.exp 1 ≤ 1 / 2 := by
    have he := Real.exp_one_lt_d9
    have h24 : 24 * r / n ≤ 24 / 200 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]; nlinarith
    nlinarith [Real.exp_pos 1]
  have e : (24 * r) ^ n / n.factorial = (24 * r / n) ^ n * ((n:ℝ) ^ n / n.factorial) := by
    rw [div_pow]; field_simp
  have hpow : (24 * r / n) ^ n * ((n:ℝ) ^ n / n.factorial) ≤ (1 / 2) ^ n := by
    calc (24 * r / n) ^ n * ((n:ℝ) ^ n / n.factorial) ≤ (24 * r / n) ^ n * Real.exp n := by
          gcongr
      _ = (24 * r / n * Real.exp 1) ^ n := by rw [mul_pow, Real.exp_one_pow]
      _ ≤ (1 / 2) ^ n := by gcongr
  have h2 : ((1:ℝ) / 2) ^ n ≤ 1 / n := by
    rw [one_div_pow, one_div_le_one_div (by positivity) hn0]
    exact_mod_cast n.lt_two_pow_self.le
  rw [e]
  exact hpow.trans (h2.trans (one_div_le_one_div_of_le (by positivity) hn))

/-- The chain from a of k + 1 steps during (0, r]. -/
def chainSet (r : Time) (a : ℤ) (k : ℕ) : Set Film :=
  {f | chain (frames f) 0 (k + 1) a (Set.Ioc 0 r)}

/-- The depth bound (24 r)^{k+1}/(k+1)! with k + 1 ≥ 200 r. -/
lemma chain_prob (hcρ : MarkedClocks α ρ frames flags) {r : Time} (hr : 0 < (r:ℝ)) (a : ℤ)
    {k : ℕ} (hk : 200 * (r:ℝ) ≤ k + 1) :
    ρ.real (toMeasurable ρ (chainSet r a k)) ≤ 1 / (200 * r) := by
  rw [measureReal_def, measure_toMeasurable, ← measureReal_def]
  obtain ⟨hD, -⟩ := depth_and_good hcρ.1
  have h := (hD 0 r (zero_le (a := r)) a (k + 1) (by omega)).2
  simp only [NNReal.coe_zero, sub_zero] at h
  refine h.trans (chain_tail hr ?_)
  push_cast
  exact hk

end Profile

/-! ### The separated covariance -/

section Sep

variable {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]

lemma ball_disjoint {r : Time} (h1 : 1 ≤ (r:ℝ)) {k : ℕ} (hk : (k:ℝ) < 200 * r + 1) {A : ℝ}
    (hA : 2000 ≤ A) {a b : ℤ} (hab : A * r ≤ |((b - a : ℤ) : ℝ)|) :
    Disjoint (ballRows a k) (ballRows b k) := by
  refine Set.disjoint_left.2 fun z hza hzb => ?_
  simp only [ballRows, Set.mem_ofPred_eq] at hza hzb
  have hba : |b - a| ≤ 8 * (k:ℤ) + 8 := by
    have h := abs_sub_le b z a
    rw [abs_sub_comm b z] at h
    linarith
  have hba' : |((b - a : ℤ) : ℝ)| ≤ 8 * k + 8 := by
    rw [← Int.cast_abs]; exact_mod_cast hba
  have : 2000 * (r:ℝ) ≤ A * r := mul_le_mul_of_nonneg_right hA (by linarith)
  linarith

lemma dev_bound (hcρ : MarkedClocks α ρ frames flags) {r : Time} {k : ℕ} {L c : ℝ}
    (hL : 0 < L) (x : ℤ) :
    ∀ᵐ f ∂ρ, |(prof r x f - c) - clipB L (tprof r x k f - c)| ≤ |prof r x f - c| ^ 4 / L ^ 3 +
      2 * L * (toMeasurable ρ (chainSet r x k)).indicator (fun _ => 1) f := by
  filter_upwards [film_ready hcρ] with f hf
  by_cases hc : f ∈ chainSet r x k
  · have hm : f ∈ toMeasurable ρ (chainSet r x k) := subset_toMeasurable _ _ hc
    rw [Set.indicator_of_mem hm, mul_one]
    have h1 := abs_sub (prof r x f - c) (clipB L (tprof r x k f - c))
    have h2 := abs_clipB hL.le (tprof r x k f - c)
    have h3 := abs_le_trunc (x := prof r x f - c) hL
    linarith
  · have he : prof r x f = tprof r x k f := prof_eq_tprof hf hc
    rw [← he]
    have h1 := clip_err (x := prof r x f - c) hL
    have h2 : 0 ≤ 2 * L * (toMeasurable ρ (chainSet r x k)).indicator (fun _ => (1:ℝ)) f :=
      mul_nonneg (by linarith) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    linarith

lemma final_arith {K M L p ε r : ℝ} (hK1 : 1 ≤ K) (hKε : 54 / ε ≤ K) (hε : 0 < ε)
    (hM : 0 < M) (hL : L = K * M) (hr : 0 < r) (hp : p = 1 / (200 * r)) (hrK : K ^ 2 / ε ≤ r) :
    15 * M ^ 4 / L ^ 2 + 3 * M ^ 8 / L ^ 6 + 9 * M ^ 5 / L ^ 3 + 6 * L ^ 2 * p +
      6 * M * L * p ≤ ε * M ^ 2 := by
  have hK : 0 < K := by linarith
  have e1 : 15 * M ^ 4 / L ^ 2 = M ^ 2 * (15 / K ^ 2) := by rw [hL]; field_simp
  have e2 : 3 * M ^ 8 / L ^ 6 = M ^ 2 * (3 / K ^ 6) := by rw [hL]; field_simp
  have e3 : 9 * M ^ 5 / L ^ 3 = M ^ 2 * (9 / K ^ 3) := by rw [hL]; field_simp
  have e4 : 6 * L ^ 2 * p + 6 * M * L * p = M ^ 2 * (6 * K ^ 2 * p + 6 * K * p) := by
    rw [hL]; ring
  have hKK : K ≤ K ^ 2 := by nlinarith
  have b1 : 3 / K ^ 6 ≤ 3 / K ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hK1 (by norm_num))
  have b2 : 9 / K ^ 3 ≤ 9 / K ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hK1 (by norm_num))
  have b3 : 27 / K ^ 2 ≤ ε / 2 := by
    have h54 : 54 ≤ K * ε := (div_le_iff₀ hε).1 hKε
    have : 27 / K ^ 2 ≤ 27 / K := div_le_div_of_nonneg_left (by norm_num) hK hKK
    refine this.trans ?_
    rw [div_le_iff₀ hK]
    linarith
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have b4 : 6 * K ^ 2 * p + 6 * K * p ≤ 12 * K ^ 2 * p := by nlinarith
  have b5 : 12 * K ^ 2 * p ≤ ε / 2 := by
    have hK2 : K ^ 2 ≤ r * ε := (div_le_iff₀ hε).1 hrK
    rw [hp]
    have : 12 * K ^ 2 * (1 / (200 * r)) = 12 * K ^ 2 / (200 * r) := by ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have hsum : 15 / K ^ 2 + 3 / K ^ 6 + 9 / K ^ 3 + (6 * K ^ 2 * p + 6 * K * p) ≤ ε := by
    have : 15 / K ^ 2 + 3 / K ^ 2 + 9 / K ^ 2 = 27 / K ^ 2 := by ring
    linarith
  calc 15 * M ^ 4 / L ^ 2 + 3 * M ^ 8 / L ^ 6 + 9 * M ^ 5 / L ^ 3 + 6 * L ^ 2 * p +
        6 * M * L * p = M ^ 2 * (15 / K ^ 2 + 3 / K ^ 6 + 9 / K ^ 3 +
          (6 * K ^ 2 * p + 6 * K * p)) := by
        rw [add_assoc _ (6 * L ^ 2 * p), e4, e1, e2, e3]; ring
    _ ≤ M ^ 2 * ε := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε * M ^ 2 := mul_comm _ _

/-- Separated covariance, film level, physical units. For every ε > 0 there is r₀ (law, α, ε only)
such that for r ≥ r₀, every horizon T ≥ r and all sites with
|b − a| ≥ A r, A ≥ A₀, the covariance of the flat scores f_r(a), f_r(b) is at most ε M_r².
A₀ is an absolute constant from the depth bound (radius 4k + 4 with k of order r). -/
theorem sep_cov {α : unitInterval} {ρ : Measure Film} [IsProbabilityMeasure ρ]
    (hcρ : MarkedClocks α ρ frames flags) (hα : 0 < (α:ℝ)) :
    ∃ A₀ : ℝ, 10 ≤ A₀ ∧ ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, ∀ r : Time, r₀ ≤ r →
      ∀ T : ℝ, (r:ℝ) ≤ T → ∀ A : ℝ, A₀ ≤ A → ∀ a b : ℤ, A * r ≤ |((b - a : ℤ) : ℝ)| →
        |covariance (prof r a) (prof r b) ρ| ≤
          ε * Mr ρ frames flags (velocity ρ frames (marks ∘ flags) 0) T r ^ 2 := by
  refine ⟨2000, by norm_num, fun ε hε => ?_⟩
  set K : ℝ := (⌈54 / ε⌉₊ : ℝ) + 1 with hKdef
  have hK1 : 1 ≤ K := by
    have := Nat.cast_nonneg (α := ℝ) ⌈54 / ε⌉₊
    linarith
  have hKε : 54 / ε ≤ K := by
    have := Nat.le_ceil (54 / ε)
    linarith
  refine ⟨max 1 (K ^ 2 / ε), fun r hr T hT A hA a b hab => ?_⟩
  set v := velocity ρ frames (marks ∘ flags) 0 with hv
  set M := Mr ρ frames flags v T r with hMdef
  have h1 : 1 ≤ (r:ℝ) := le_trans (le_max_left _ _) hr
  have hrK : K ^ 2 / ε ≤ r := le_trans (le_max_right _ _) hr
  have hr0 : 0 < (r:ℝ) := by linarith
  have hM1 : 1 ≤ M := by
    have hk : 1 ≤ Kh ρ frames flags v T := le_max_left _ _
    have hp : 1 ≤ (r:ℝ) ^ ae := Real.one_le_rpow h1 (by norm_num [ae])
    calc (1:ℝ) = 1 * 1 := by ring
      _ ≤ _ := mul_le_mul hk hp zero_le_one (by linarith)
  have hM : 0 < M := by linarith
  set k : ℕ := ⌈200 * (r:ℝ)⌉₊ with hkdef
  have hk1 : 200 * (r:ℝ) ≤ k := Nat.le_ceil _
  have hk2 : (k:ℝ) < 200 * r + 1 := Nat.ceil_lt_add_one (by positivity)
  set L := K * M with hLdef
  have hL : 0 < L := mul_pos (by linarith) hM
  have hdis := ball_disjoint h1 hk2 hA hab
  set c : ℝ := r * v with hc
  have pE := chain_prob (ρ := ρ) hcρ hr0 a (k := k) (by linarith)
  have pF := chain_prob (ρ := ρ) hcρ hr0 b (k := k) (by linarith)
  have hcov := cov_trunc (μ := ρ) (X := fun f => prof r a f - c) (Y := fun f => prof r b f - c)
    (A := fun f => clipB L (tprof r a k f - c)) (B := fun f => clipB L (tprof r b k f - c))
    hL hM ((prof_meas r a).sub_const c) ((prof_meas r b).sub_const c)
    ((clipB_meas L).comp ((tprof_meas r a k).sub_const c))
    ((clipB_meas L).comp ((tprof_meas r b k).sub_const c))
    (measurableSet_toMeasurable _ _) (measurableSet_toMeasurable _ _)
    (cprof_pow_int hcρ hα r a) (cprof_pow_int hcρ hα r b)
    (cprof_moment hcρ hα h1 hT a) (cprof_moment hcρ hα h1 hT b)
    (tprof_indep (φ := fun x => clipB L (x - c)) (ψ := fun x => clipB L (x - c)) hcρ hdis
      ((clipB_meas L).comp (measurable_id.sub_const c))
      ((clipB_meas L).comp (measurable_id.sub_const c)))
    (fun _ => abs_clipB hL.le _) (fun _ => abs_clipB hL.le _)
    (dev_bound hcρ hL a) (dev_bound hcρ hL b) pE pF
  have hcv : covariance (prof r a) (prof r b) ρ =
      covariance (fun f => prof r a f - c) (fun f => prof r b f - c) ρ := by
    rw [covariance_sub_const_left (prof_int hcρ hα r a),
      covariance_sub_const_right (prof_int hcρ hα r b)]
  rw [hcv]
  exact hcov.trans (final_arith hK1 hKε hε hM hLdef hr0 rfl hrK)

end Sep

end TetrominoDeposition.Cell.Edge
