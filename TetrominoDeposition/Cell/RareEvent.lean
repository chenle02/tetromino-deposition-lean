/-
Le Chen. Local observations of one-cell scores on the line. Book, Chapter 14, physical clock.
-/
module

public import TetrominoDeposition.Cell.SmallWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D Y : Ω → ℝ} {S : Set Ω} {c k r : ℝ}

omit [IsProbabilityMeasure P] in
lemma scale_integral (hy : Integrable Y P) (hi : Integrable D P)
    (hb : ∀ᵐ ω ∂P, Y ω ^ 2 ≤ D ω) (hs : P.real S ≤ (k*r)^2)
    (hf : P S ≠ ⊤) (hc : 0 < c) (hr : 0 < r) :
    2 * c * |(∫ ω in S, Y ω ∂P) / r| ≤ c^2 * (∫ ω in S, D ω ∂P) + k^2 := by
  have h₁ : IntegrableOn (fun ω => (2*c*r) * |Y ω|) S P :=
    (hy.abs.const_mul _).integrableOn
  have h₂ : IntegrableOn (fun ω => (c*r)^2 * D ω + 1) S P :=
    (hi.integrableOn.const_mul _).add (integrableOn_const hf)
  have e := integral_mono_ae h₁ h₂ (by
    filter_upwards [ae_restrict_of_ae hb] with ω hw
    have hpos := mul_le_mul_of_nonneg_left hw (sq_nonneg (c*r))
    have hs := sq_nonneg (c*r*|Y ω|-1)
    rw [sub_sq,mul_pow,sq_abs] at hs
    linarith)
  rw [integral_const_mul,integral_add (hi.integrableOn.const_mul _) (integrableOn_const hf),
    integral_const_mul,setIntegral_const,smul_eq_mul,mul_one] at e
  have ha : |∫ ω in S, Y ω ∂P| ≤ ∫ ω in S, |Y ω| ∂P :=
    abs_integral_le_integral_abs
  have h₃ := (mul_le_mul_of_nonneg_left ha (show 0 ≤ 2*c*r by positivity)).trans e
  rw [abs_div,abs_of_pos hr,← mul_div_assoc,div_le_iff₀ hr]
  apply le_of_mul_le_mul_right _ hr
  linarith

lemma rare_mass_zero {S : ℝ → Set Ω} (k : ℝ)
    (hs : ∀ r : ℝ, 0 < r → P.real (S r) ≤ (k*r)^2) :
    Tendsto (P ∘ S) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => P.real (S r)) (𝓝[>] 0) (𝓝 0) := by
    have hyp : Tendsto (fun r : ℝ => (k*r)^2) (𝓝[>] 0) (𝓝 0) := by
      have hh : Continuous (fun r : ℝ => (k*r)^2) := by fun_prop
      simpa using (hh.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hyp
      (.of_forall fun _ => measureReal_nonneg) (eventually_mem_nhdsWithin.mono hs)
  simpa only [comp_def,ofReal_measureReal (measure_ne_top P _),ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal ht

end TetrominoDeposition.Cell
