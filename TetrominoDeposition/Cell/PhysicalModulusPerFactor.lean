/-
Le Chen. B09 per-piece exponential factor and its lintegral bound from the Z tail, and bridge
from a non-vanishing ENNReal majorant bound to a real measurable majorant H with exponential
lintegral bound.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusBinsAlg
public import TetrominoDeposition.Cell.PhysicalModulusMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

def binsFactor (F : ℝ → Time → Time → (Counts × Marks) → ℝ)
    (θ z Wp Kpen : ℝ) (wp d : Time) (a b : ℤ) :
    Counts × Marks → ℝ≥0∞ :=
  fun r => ENNReal.ofReal
    (Real.exp (θ * (F (zLab z Wp a) wp d r - Kpen * gapVal a b)))

lemma binsFactor_measurable {F : ℝ → Time → Time → (Counts × Marks) → ℝ}
    {θ z Wp Kpen : ℝ} {wp d : Time} {a b : ℤ}
    (hFmeas : Measurable (F (zLab z Wp a) wp d)) :
    Measurable (binsFactor F θ z Wp Kpen wp d a b) := by
  unfold binsFactor
  have h1 : Measurable (fun r : Counts × Marks =>
      F (zLab z Wp a) wp d r - Kpen * gapVal a b) :=
    hFmeas.sub measurable_const
  exact (Real.continuous_exp.measurable.comp (measurable_const.mul h1)).ennreal_ofReal

lemma binsFactor_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M)
    {F : ℝ → Time → Time → (Counts × Marks) → ℝ}
    {θ Cz cz z Wp Kpen : ℝ} {wp d : Time} {a b : ℤ}
    (hFmeas : Measurable (F (zLab z Wp a) wp d))
    (hCz : 0 < Cz) (hcz : 0 < cz) (hθ : 0 < θ) (hθcz : θ < cz)
    (hTail : ∀ h : ℝ, 1 ≤ h → P.real {ω | h < F (zLab z Wp a) wp d
      (modSlab (N ω) (marks (M ω)) wp (wp + d))} ≤ Cz * Real.exp (-(cz * h))) :
    (∫⁻ ω, binsFactor F θ z Wp Kpen wp d a b
      (modSlab (N ω) (marks (M ω)) wp (wp + d)) ∂P) ≤
      gapW (θ * Kpen) a b * ENNReal.ofReal (expMomentBound Cz cz θ) := by
  have hZmeas : Measurable (fun ω : Ω => F (zLab z Wp a) wp d
      (modSlab (N ω) (marks (M ω)) wp (wp + d))) :=
    hFmeas.comp ((measurable_modSlab_pair wp (wp + d)).comp
      (hM.1.1.prodMk (marks_meas.comp hM.2.1)))
  have hZint := tail_exp_moment (Z := fun ω : Ω => F (zLab z Wp a) wp d
      (modSlab (N ω) (marks (M ω)) wp (wp + d))) hZmeas hCz hcz hθ hθcz hTail
  have hfun : ∀ ω : Ω, binsFactor F θ z Wp Kpen wp d a b
      (modSlab (N ω) (marks (M ω)) wp (wp + d)) =
      ENNReal.ofReal (Real.exp (-(θ * Kpen) * gapVal a b)) *
        ENNReal.ofReal (Real.exp (θ * F (zLab z Wp a) wp d
          (modSlab (N ω) (marks (M ω)) wp (wp + d)))) := by
    intro ω
    unfold binsFactor
    have he : θ * (F (zLab z Wp a) wp d (modSlab (N ω) (marks (M ω)) wp (wp + d)) -
        Kpen * gapVal a b) =
        (-(θ * Kpen) * gapVal a b) +
          θ * F (zLab z Wp a) wp d (modSlab (N ω) (marks (M ω)) wp (wp + d)) := by ring
    rw [he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hfun)]
  have hexp_meas : Measurable (fun ω : Ω => ENNReal.ofReal (Real.exp (θ *
      F (zLab z Wp a) wp d (modSlab (N ω) (marks (M ω)) wp (wp + d))))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hZmeas)).ennreal_ofReal
  rw [lintegral_const_mul _ hexp_meas]
  refine le_trans (mul_le_mul'
    (a := ENNReal.ofReal (Real.exp (-(θ * Kpen) * gapVal a b)))
    (b := ENNReal.ofReal (Real.exp (-(θ * Kpen) * gapVal a b))) le_rfl hZint) ?_
  exact le_of_eq (by rfl)

lemma majorant_from_ENN {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (S : Ω → ℝ≥0∞) (hS : Measurable S)
    {q Bfin : ℝ} (hq : 0 < q) (hB0 : 0 ≤ Bfin)
    (hSint : (∫⁻ ω, S ω ∂P) ≤ ENNReal.ofReal Bfin)
    (obj : Ω → Set ℝ)
    (hdom : ∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ obj ω →
      ENNReal.ofReal (Real.exp (q * u)) ≤ S ω) :
    ∃ H : Ω → ℝ, Measurable H ∧
      (∀ᵐ ω ∂P, ∀ u : ℝ, u ∈ obj ω → u ≤ H ω) ∧
      (∫⁻ ω, ENNReal.ofReal (Real.exp (q * H ω)) ∂P) ≤
        ENNReal.ofReal (Bfin + 1) := by
  set S' : Ω → ℝ≥0∞ := fun ω => S ω + ENNReal.ofReal 1 with hS'def
  have hS'meas : Measurable S' := hS.add measurable_const
  have hS'ge : ∀ ω, (1 : ℝ≥0∞) ≤ S' ω := by
    intro ω
    rw [hS'def]
    simp
  have hS'pos : ∀ ω, (0 : ℝ≥0∞) < S' ω := by
    intro ω
    exact lt_of_lt_of_le (by simp) (hS'ge ω)
  have hS'int : (∫⁻ ω, S' ω ∂P) ≤ ENNReal.ofReal (Bfin + 1) := by
    have hlin : (∫⁻ ω, S' ω ∂P) = (∫⁻ ω, S ω ∂P) + ENNReal.ofReal 1 := by
      have h := lintegral_add_left (μ := P) hS (fun _ : Ω => ENNReal.ofReal 1)
      rw [lintegral_const, measure_univ, mul_one] at h
      simpa only [hS'def] using h
    rw [hlin]
    have hadd := add_le_add hSint (le_refl (ENNReal.ofReal 1))
    rw [← ENNReal.ofReal_add hB0 (by norm_num : (0 : ℝ) ≤ 1)] at hadd
    exact hadd
  have hS'ne_top : ∀ᵐ ω ∂P, S' ω ≠ ∞ := by
    have hlt : (∫⁻ ω, S' ω ∂P) < ∞ :=
      lt_of_le_of_lt hS'int ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top hS'meas (ne_of_lt hlt)] with ω hω
    exact ne_of_lt hω
  refine ⟨fun ω => Real.log ((S' ω).toReal) / q, ?_, ?_, ?_⟩
  · exact (Real.measurable_log.comp hS'meas.ennreal_toReal).div measurable_const
  · filter_upwards [hdom, hS'ne_top] with ω hω hne_top u hu
    have hle : ENNReal.ofReal (Real.exp (q * u)) ≤ S' ω :=
      le_trans (hω u hu) (by simp [hS'def])
    have hle' : Real.exp (q * u) ≤ (S' ω).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle
    have hLpos : 0 < (S' ω).toReal := ENNReal.toReal_pos (hS'pos ω).ne' hne_top
    have hlog := Real.log_le_log (Real.exp_pos _) hle'
    rw [Real.log_exp] at hlog
    exact (le_div_iff₀ hq).mpr (by linarith)
  · have hmono : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (q *
        (Real.log ((S' ω).toReal) / q))) ≤ S' ω := by
      filter_upwards [hS'ne_top] with ω hne_top
      have hLpos : 0 < (S' ω).toReal := ENNReal.toReal_pos (hS'pos ω).ne' hne_top
      have hqc : q * (Real.log ((S' ω).toReal) / q) =
          Real.log ((S' ω).toReal) := by
        field_simp
      rw [hqc, Real.exp_log hLpos, ENNReal.ofReal_toReal hne_top]
    exact le_trans (lintegral_mono_ae hmono) hS'int

end PhysicalModulus

end TetrominoDeposition.Cell
