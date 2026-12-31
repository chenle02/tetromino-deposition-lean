/-
Le Chen. Expectation envelope bounds for l0Val sums over random cone boxes via
exponential depth moments and Young's inequality with geometric tails.
-/

module
public import TetrominoDeposition.Exchange.PriceIdentity.PassEnv
public import TetrominoDeposition.Exchange.PriceIdentity.CountMom
public import TetrominoDeposition.Cell.OneCellLaw
public import TetrominoDeposition.Cell.ExpectedDepth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity
open Graphical Cell PriceTable

lemma young_real {x α : ℝ} (hα : 0 < α) : x ≤ (α/2) * x ^ 2 + (1 / (2 * α)) := by
  have h1 : (0 : ℝ) < 2 * α := by positivity
  apply le_of_mul_le_mul_left (a := 2 * α) _ h1
  have hcalc : (2 * α) * ((α/2) * x ^ 2 + (1 / (2 * α))) = α ^ 2 * x ^ 2 + 1 := by
    field_simp
  rw [hcalc]
  nlinarith [sq_nonneg (α * x - 1)]

def envK (hor : Time) : ℝ := Real.exp (Real.exp 8 * (24 * (hor : ℝ)))

lemma eps8_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hor : Time) (z : ℤ) :
    Integrable (fun ω => Real.exp (8 * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ))) P ∧
      (∫ ω, Real.exp (8 * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ)) ∂P) ≤ envK hor ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (8 * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ))) ∂P) ≤
        ENNReal.ofReal (envK hor) := by
  have hC : Clocks P N := hMC.1
  have hf := (full_depth hC z (initialWindow hor) .output).2.2.2.2 (8 : ℝ)
  have hv1 : ((initialWindow hor).val.1 : ℝ) = 0 := rfl
  have hv2 : ((initialWindow hor).val.2 : ℝ) = (hor : ℝ) := rfl
  have hmean : (∫ ω, Real.exp (8 * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ)) ∂P) ≤ envK hor := by
    unfold envK
    have ha0 : (24 * (((initialWindow hor).val.2 : ℝ) - (initialWindow hor).val.1)) =
        24 * (hor : ℝ) := by rw [hv1, hv2, sub_zero]
    rw [ha0] at hf
    exact hf.2
  have hnn : ∀ᵐ ω ∂P, (0 : ℝ) ≤ Real.exp (8 * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ)) :=
    Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le
  have heq := ofReal_integral_eq_lintegral_ofReal (f := fun ω => Real.exp (8 * (scoreDepth (N ω) z (initialWindow hor) .output : ℝ))) hf.1 hnn
  refine ⟨hf.1, hmean, ?_⟩
  rw [← heq]
  exact ENNReal.ofReal_le_ofReal hmean

lemma inner_young_lintegral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Bits} {α : unitInterval}
    (hMC : MarkedClocks α P N B) (hg : ∀ᵐ ω ∂P, good (N ω) ∧ exactDepth (N ω))
    (hor : Time) (y s0 : ℤ) :
    (∫⁻ ω, ({ω | (|y - s0| - 1) / 4 ≤
        (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)}.indicator
      (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y))) ω ∂P) ≤
      ENNReal.ofReal (envK hor * Real.exp (-(|y - s0| - 1))) := by
  classical
  set eps : ℝ := (|y - s0| - 1) / 4 with heps
  set α : ℝ := Real.exp (-4 * eps) with hαdef
  have hαpos : 0 < α := Real.exp_pos _
  have hαne : α ≠ 0 := ne_of_gt hαpos
  set A : Set Ω := {ω | eps ≤ (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)} with hAdef
  have hDs_ae : AEMeasurable (fun ω => (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)) P := by
    have h1 := (full_depth hMC.1 s0 (initialWindow hor) .output).2.1
    exact (by fun_prop : Measurable (fun n : ℕ => (n : ℝ))).comp_aemeasurable h1
  have hA_nm : NullMeasurableSet A P :=
    nullMeasurableSet_le measurable_const.aemeasurable hDs_ae
  have hx_ae : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y) P := by
    have h := lineScore_ae (cell_inputs hMC) y (initialWindow hor) .output 0
    simpa only [l0Val, Function.comp_apply] using h
  have hx2_ae : AEMeasurable (fun ω => l0Val (N ω) (B ω) hor y ^ 2) P :=
    (by fun_prop : Measurable (fun r : ℝ => r ^ 2)).comp_aemeasurable hx_ae
  have hax2_ae : AEMeasurable (fun ω => (α/2) * l0Val (N ω) (B ω) hor y ^ 2) P :=
    (by fun_prop : Measurable (fun r : ℝ => (α/2) * r ^ 2)).comp_aemeasurable hx_ae
  have hDy := eps8_bound hMC hor y
  have hDs := eps8_bound hMC hor s0
  have hbound_x2 : ∀ᵐ ω ∂P, l0Val (N ω) (B ω) hor y ^ 2 ≤
      Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) := by
    filter_upwards [hg] with ω hω
    have hx0 : 0 ≤ l0Val (N ω) (B ω) hor y := l0Val_nonneg (b := B ω) hω.1 hω.2 hor y
    unfold l0Val at hx0
    have hxu := score_bound (b := marks (B ω)) (z := y) (w := initialWindow hor)
      (side := .output) (u := 0) hω.1 hω.2
    simp only [abs_zero, add_zero, mul_one] at hxu
    have hD0 : (0 : ℝ) ≤ (scoreDepth (N ω) y (initialWindow hor) .output : ℝ) := by positivity
    have hsq : (4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) ^ 2 ≤
        Real.exp (2 * (4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) :=
      sq_le_exp_two_mul (by positivity)
    rw [show 2 * (4 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ)) =
      8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ) by ring] at hsq
    unfold l0Val
    nlinarith
  have hx2_lint : (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤
      ENNReal.ofReal (envK hor) := by
    have h1 : (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤
        ∫⁻ ω, ENNReal.ofReal (Real.exp (8 * (scoreDepth (N ω) y (initialWindow hor) .output : ℝ))) ∂P := by
      apply lintegral_mono_ae
      filter_upwards [hbound_x2] with ω hω
      exact ENNReal.ofReal_le_ofReal hω
    exact h1.trans hDy.2.2
  set b2 : Ω → ℝ := fun ω => Real.exp (8 * (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ) - 8 * eps) with hb2def
  have hb2_eq : b2 = fun ω => Real.exp (-8 * eps) *
      Real.exp (8 * (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ)) := by
    funext ω
    simp only [b2]
    rw [← Real.exp_add]
    congr 1
    ring
  have hb2_ae : AEMeasurable b2 P := by
    rw [hb2def]
    exact (by fun_prop : Measurable (fun r : ℝ => Real.exp (8 * r - 8 * eps))).comp_aemeasurable hDs_ae
  have hb2_ofreal_ae : AEMeasurable (fun ω => ENNReal.ofReal (b2 ω)) P := ENNReal.measurable_ofReal.comp_aemeasurable hb2_ae
  have hb2_int : Integrable b2 P := by
    rw [hb2_eq]
    exact hDs.1.const_mul _
  have hb2_lint : (∫⁻ ω, ENNReal.ofReal (b2 ω) ∂P) ≤
      ENNReal.ofReal (Real.exp (-8 * eps) * envK hor) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hb2_int
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [hb2_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left hDs.2.1 (Real.exp_pos _).le
  have hHnn1 : ∀ ω, (0 : ℝ) ≤ (α/2) * l0Val (N ω) (B ω) hor y ^ 2 :=
    fun ω => mul_nonneg (by positivity) (sq_nonneg _)
  have hHnn2 : ∀ ω, (0 : ℝ) ≤ (1 / (2 * α)) * b2 ω :=
    fun ω => mul_nonneg (by positivity) (Real.exp_pos _).le
  have hT_le : ∀ᵐ ω ∂P, A.indicator (fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y)) ω ≤
      ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) * b2 ω) := by
    filter_upwards [hg] with ω hω
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem hωA]
      apply ENNReal.ofReal_le_ofReal
      have hyoung : l0Val (N ω) (B ω) hor y ≤
          (α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) := young_real hαpos
      have hAeps : eps ≤ (scoreDepth (N ω) s0 (initialWindow hor) .output : ℝ) := hωA
      have hb2ge : (1 : ℝ) ≤ b2 ω := by
        rw [hb2def]
        dsimp only
        apply Real.one_le_exp
        linarith
      have hcoef : (0 : ℝ) ≤ 1 / (2 * α) := by positivity
      nlinarith
    · rw [Set.indicator_of_notMem hωA]
      exact bot_le
  have hcalc : (∫⁻ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) * b2 ω) ∂P) ≤
      ENNReal.ofReal (envK hor * Real.exp (-(|y - s0| - 1))) := by
    have hof_add : ∀ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2 + (1 / (2 * α)) * b2 ω) =
        ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2) +
          ENNReal.ofReal ((1 / (2 * α)) * b2 ω) :=
      fun ω => ENNReal.ofReal_add (hHnn1 ω) (hHnn2 ω)
    simp_rw [hof_add]
    rw [lintegral_add_left' (f := fun ω => ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2)) (ENNReal.measurable_ofReal.comp_aemeasurable hax2_ae)]
    have h1 : (∫⁻ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2) ∂P) ≤
        ENNReal.ofReal ((α/2) * envK hor) := by
      have hof : ∀ ω, ENNReal.ofReal ((α/2) * l0Val (N ω) (B ω) hor y ^ 2) =
          ENNReal.ofReal (α/2) * ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) :=
        fun ω => ENNReal.ofReal_mul (by positivity)
      simp_rw [hof]
      rw [lintegral_const_mul'' _ (f := fun ω => ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2)) (ENNReal.measurable_ofReal.comp_aemeasurable hx2_ae)]
      calc ENNReal.ofReal (α / 2) * (∫⁻ ω, ENNReal.ofReal (l0Val (N ω) (B ω) hor y ^ 2) ∂P)
          ≤ ENNReal.ofReal (α / 2) * ENNReal.ofReal (envK hor) := mul_le_mul_of_nonneg_left hx2_lint (by positivity)
        _ = ENNReal.ofReal ((α / 2) * envK hor) := (ENNReal.ofReal_mul (by positivity)).symm
    have h2 : (∫⁻ ω, ENNReal.ofReal ((1 / (2 * α)) * b2 ω) ∂P) ≤
        ENNReal.ofReal ((1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) := by
      have hof : ∀ ω, ENNReal.ofReal ((1 / (2 * α)) * b2 ω) =
          ENNReal.ofReal (1 / (2 * α)) * ENNReal.ofReal (b2 ω) :=
        fun ω => ENNReal.ofReal_mul (by positivity)
      simp_rw [hof]
      rw [lintegral_const_mul'' _ (f := fun ω => ENNReal.ofReal (b2 ω)) (hb2_ofreal_ae)]
      calc ENNReal.ofReal (1 / (2 * α)) * (∫⁻ ω, ENNReal.ofReal (b2 ω) ∂P)
          ≤ ENNReal.ofReal (1 / (2 * α)) * ENNReal.ofReal (Real.exp (-8 * eps) * envK hor) := mul_le_mul_of_nonneg_left hb2_lint (by positivity)
        _ = ENNReal.ofReal ((1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) := (ENNReal.ofReal_mul (by positivity)).symm
    have heq_add : ENNReal.ofReal ((α / 2) * envK hor) +
        ENNReal.ofReal ((1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) =
        ENNReal.ofReal ((α / 2) * envK hor + (1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor)) := by
      have hK : (0:ℝ) ≤ envK hor := le_of_lt (Real.exp_pos _)
      have hα0 := hαpos.le
      rw [ENNReal.ofReal_add]
      · positivity
      · positivity
    have hα2 : α * α = Real.exp (-8 * eps) := by
      rw [hαdef, ← Real.exp_add]
      congr 1
      ring
    have h1coef : (1 / (2 * α)) * Real.exp (-8 * eps) = α / 2 := by
      apply mul_left_cancel₀ (show (2 * α) ≠ 0 by positivity)
      have hL : (2 * α) * ((1 / (2 * α)) * Real.exp (-8 * eps)) = Real.exp (-8 * eps) := by field_simp
      rw [hL, ← hα2]
      ring
    have hexpeq : envK hor * Real.exp (-(|y - s0| - 1)) =
        (α / 2) * envK hor + (1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor) := by
      have hrearr : (1 / (2 * α)) * (Real.exp (-8 * eps) * envK hor) = α / 2 * envK hor := by
        rw [← mul_assoc, h1coef]
      rw [hrearr]
      rw [show -(|y - s0| - 1) = -4 * eps by rw [heps]; ring]
      rw [← hαdef]
      ring
    refine (add_le_add h1 h2).trans ?_
    rw [heq_add, ← hexpeq]
  have hmono := lintegral_mono_ae hT_le
  exact hmono.trans hcalc
