/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Estimates for the clock
record of the upright bar. Adapted from Cell.PhysicalModulus modules PerFactor,BinsPerV.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofProduct
public import TetrominoDeposition.Sh.UprightRatiosProofRange

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

namespace Modulus

open Cell Endgame Function Cell.PhysicalScaleRatio Cell.PhysicalModulus
open scoped ENNReal Classical

lemma binsFactor_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N)
    {F : ℝ → Time → Time → (Counts × Marks) → ℝ}
    {θ Cz cz z Wp Kpen : ℝ} {wp d : Time} {a b : ℤ}
    (hFmeas : Measurable (F (zLab z Wp a) wp d))
    (hCz : 0 < Cz) (hcz : 0 < cz) (hθ : 0 < θ) (hθcz : θ < cz)
    (hTail : ∀ h : ℝ, 1 ≤ h → P.real {ω | h < F (zLab z Wp a) wp d
      (modSlab (N ω) Upright.M wp (wp + d))} ≤ Cz * Real.exp (-(cz * h))) :
    (∫⁻ ω, binsFactor F θ z Wp Kpen wp d a b
      (modSlab (N ω) Upright.M wp (wp + d)) ∂P) ≤
      gapW (θ * Kpen) a b * ENNReal.ofReal (expMomentBound Cz cz θ) := by
  have hZmeas : Measurable (fun ω : Ω => F (zLab z Wp a) wp d
      (modSlab (N ω) Upright.M wp (wp + d))) :=
    hFmeas.comp ((measurable_modSlab_pair wp (wp + d)).comp
      (hM.1.prodMk (measurable_const (a := Upright.M))))
  have hZint := tail_exp_moment (Z := fun ω : Ω => F (zLab z Wp a) wp d
      (modSlab (N ω) Upright.M wp (wp + d))) hZmeas hCz hcz hθ hθcz hTail
  have hfun : ∀ ω : Ω, binsFactor F θ z Wp Kpen wp d a b
      (modSlab (N ω) Upright.M wp (wp + d)) =
      ENNReal.ofReal (Real.exp (-(θ * Kpen) * gapVal a b)) *
        ENNReal.ofReal (Real.exp (θ * F (zLab z Wp a) wp d
          (modSlab (N ω) Upright.M wp (wp + d)))) := by
    intro ω
    unfold binsFactor
    have he : θ * (F (zLab z Wp a) wp d (modSlab (N ω) Upright.M wp (wp + d)) -
        Kpen * gapVal a b) =
        (-(θ * Kpen) * gapVal a b) +
          θ * F (zLab z Wp a) wp d (modSlab (N ω) Upright.M wp (wp + d)) := by ring
    rw [he, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_congr_ae (Filter.Eventually.of_forall hfun)]
  have hexp_meas : Measurable (fun ω : Ω => ENNReal.ofReal (Real.exp (θ *
      F (zLab z Wp a) wp d (modSlab (N ω) Upright.M wp (wp + d))))) :=
    (Real.continuous_exp.measurable.comp (measurable_const.mul hZmeas)).ennreal_ofReal
  rw [lintegral_const_mul _ hexp_meas]
  refine le_trans (mul_le_mul'
    (a := ENNReal.ofReal (Real.exp (-(θ * Kpen) * gapVal a b)))
    (b := ENNReal.ofReal (Real.exp (-(θ * Kpen) * gapVal a b))) le_rfl hZint) ?_
  exact le_of_eq (by rfl)

lemma binsFactorG_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {w d : Time} {KZ C₀ v0 t₀ : ℝ} {ht₀ : 0 < t₀}
    {B : ℝ → ℝ} {θ z Wp Kpen Cz cz : ℝ} {p : ℕ} {a b : ℤ}
    (hCz : 0 < Cz) (hcz : 0 < cz) (hθ : 0 < θ) (hθcz : θ < cz)
    (hTail : ∀ h : ℝ, 1 ≤ h → P.real {ω | h < zRecVal KZ C₀ v0 B (zLab z Wp a) d
      (dyJ d t₀ ht₀) (modSlab (N ω) Upright.M (gridT w d p)
        (gridT w d p + d))} ≤ Cz * Real.exp (-(cz * h))) :
    (∫⁻ ω, binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp Kpen p a b
      (modSlab (N ω) Upright.M (gridT w d p) (gridT w d (p + 1))) ∂P) ≤
      binsChainM (θ * Kpen) (expMomentBound Cz cz θ) a b := by
  have h := binsFactor_lintegral_le hM
    (F := modZFun KZ C₀ v0 t₀ ht₀ B) (wp := gridT w d p) (d := d)
    (z := z) (Wp := Wp) (Kpen := Kpen) (a := a) (b := b)
    (modZFun_measurable KZ C₀ v0 t₀ ht₀ B (zLab z Wp a) (gridT w d p) d)
    hCz hcz hθ hθcz (by exact hTail)
  simpa only [binsFactorG, binsChainM, gridT_succ] using h

lemma bins_chainProd_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts}
    (hM : Clocks P N) {w d : Time} {KZ C₀ v0 t₀ : ℝ} {ht₀ : 0 < t₀}
    {B : ℝ → ℝ} {θ z Wp Kpen Cz cz : ℝ}
    (hCz : 0 < Cz) (hcz : 0 < cz) (hθ : 0 < θ) (hθcz : θ < cz)
    (hTail : ∀ (p : ℕ) (a : ℤ), ∀ h : ℝ, 1 ≤ h →
      P.real {ω | h < zRecVal KZ C₀ v0 B (zLab z Wp a) d
        (dyJ d t₀ ht₀) (modSlab (N ω) Upright.M (gridT w d p)
          (gridT w d p + d))} ≤ Cz * Real.exp (-(cz * h)))
    (m : ℕ) (prev : ℤ) (v : Fin m → ℤ) :
    (∫⁻ ω, (∏ j ∈ Finset.range m,
      binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp Kpen (m - 1 - j)
        (pseq prev v j) (vfun v j)
        (modSlab (N ω) Upright.M (gridT w d (m - 1 - j))
          (gridT w d (m - 1 - j + 1)))) ∂P) ≤
      cprod (binsChainF (θ * Kpen) (expMomentBound Cz cz θ)) m prev v := by
  have hrev := lintegral_rev_chain_prod hM
    (fun p a b => binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp Kpen p a b)
    (fun p a b => binsFactorG_measurable)
    (gridT w d) d (gridT_mono w d) (fun j => gridT_succ w d j)
    (binsChainM (θ * Kpen) (expMomentBound Cz cz θ))
    (fun j => pseq prev v j) (fun j => vfun v j) m
    (fun p a b => binsFactorG_lintegral_le hM hCz hcz hθ hθcz (hTail p a))
  have hceq : (∏ j ∈ Finset.range m,
      binsChainM (θ * Kpen) (expMomentBound Cz cz θ)
        (pseq prev v j) (vfun v j)) =
      cprod (binsChainF (θ * Kpen) (expMomentBound Cz cz θ)) m prev v := by
    exact (cprod_bridge (binsChainF (θ * Kpen) (expMomentBound Cz cz θ)) m prev v).symm
  exact le_trans hrev (le_of_eq hceq)

end Modulus

end TetrominoDeposition.Sh.Upright.Ratios
