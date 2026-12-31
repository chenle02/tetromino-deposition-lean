/-
Le Chen. B09 fixed label-pair per-factor lintegral bound on grid piece slabs and fixed (prev,
v) chain product lintegral bound by cprod.
-/
module

public import TetrominoDeposition.Cell.PhysicalModulusPerFactor
public import TetrominoDeposition.Cell.PhysicalModulusRevProd
public import TetrominoDeposition.Cell.PhysicalModulusZRangeAe
public import TetrominoDeposition.Cell.PhysicalModulusGridRoutes
public import TetrominoDeposition.Cell.PhysicalModulusChainTsum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter Topology
open scoped NNReal ENNReal Classical

namespace TetrominoDeposition.Cell

open Graphical Endgame PhysicalScaleRatio

namespace PhysicalModulus

def modZFun (KZ C₀ v0 t₀ : ℝ) (ht₀ : 0 < t₀) (B : ℝ → ℝ) :
    ℝ → Time → Time → (Counts × Marks) → ℝ :=
  fun z_param _w D r => zRecVal KZ C₀ v0 B z_param D (dyJ D t₀ ht₀) r

def binsFactorG (w d : Time) (KZ C₀ v0 t₀ : ℝ) (ht₀ : 0 < t₀) (B : ℝ → ℝ)
    (θ z Wp Kpen : ℝ) (p : ℕ) (a b : ℤ) : Counts × Marks → ℝ≥0∞ :=
  binsFactor (modZFun KZ C₀ v0 t₀ ht₀ B) θ z Wp Kpen (gridT w d p) d a b

def binsChainM (κ D0 : ℝ) (a b : ℤ) : ℝ≥0∞ :=
  gapW κ a b * ENNReal.ofReal D0

def binsChainF (κ D0 : ℝ) : ℕ → ℤ → ℤ → ℝ≥0∞ :=
  fun _ a b => binsChainM κ D0 a b

def binsRowA (κ D0 : ℝ) : ℝ := rowGapB κ * D0

def binsBfin (rowA : ℝ) (card m : ℕ) : ℝ := (card : ℝ) * rowA ^ m

lemma modZFun_measurable (KZ C₀ v0 t₀ : ℝ) (ht₀ : 0 < t₀) (B : ℝ → ℝ)
    (z_param : ℝ) (wp d : Time) :
    Measurable (modZFun KZ C₀ v0 t₀ ht₀ B z_param wp d) :=
  zRecVal_measurable KZ C₀ v0 B z_param d (dyJ d t₀ ht₀)

lemma binsFactorG_measurable {w d : Time} {KZ C₀ v0 t₀ : ℝ} {ht₀ : 0 < t₀}
    {B : ℝ → ℝ} {θ z Wp Kpen : ℝ} {p : ℕ} {a b : ℤ} :
    Measurable (binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp Kpen p a b) :=
  binsFactor_measurable (modZFun_measurable KZ C₀ v0 t₀ ht₀ B (zLab z Wp a) (gridT w d p) d)

lemma binsFactorG_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {w d : Time} {KZ C₀ v0 t₀ : ℝ} {ht₀ : 0 < t₀}
    {B : ℝ → ℝ} {θ z Wp Kpen Cz cz : ℝ} {p : ℕ} {a b : ℤ}
    (hCz : 0 < Cz) (hcz : 0 < cz) (hθ : 0 < θ) (hθcz : θ < cz)
    (hTail : ∀ h : ℝ, 1 ≤ h → P.real {ω | h < zRecVal KZ C₀ v0 B (zLab z Wp a) d
      (dyJ d t₀ ht₀) (modSlab (N ω) (marks (M ω)) (gridT w d p)
        (gridT w d p + d))} ≤ Cz * Real.exp (-(cz * h))) :
    (∫⁻ ω, binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp Kpen p a b
      (modSlab (N ω) (marks (M ω)) (gridT w d p) (gridT w d (p + 1))) ∂P) ≤
      binsChainM (θ * Kpen) (expMomentBound Cz cz θ) a b := by
  have h := binsFactor_lintegral_le hM
    (F := modZFun KZ C₀ v0 t₀ ht₀ B) (wp := gridT w d p) (d := d)
    (z := z) (Wp := Wp) (Kpen := Kpen) (a := a) (b := b)
    (modZFun_measurable KZ C₀ v0 t₀ ht₀ B (zLab z Wp a) (gridT w d p) d)
    hCz hcz hθ hθcz (by exact hTail)
  simpa only [binsFactorG, binsChainM, gridT_succ] using h

lemma binsChainF_row_le {κ D0 : ℝ} (hκ : 0 < κ) (hD0 : 0 < D0)
    (j : ℕ) (k : ℤ) :
    (∑' b : ℤ, binsChainF κ D0 j k b) ≤
      ENNReal.ofReal (binsRowA κ D0) := by
  have hD0pos := hD0
  have hrb : 0 < rowGapB κ := rowGapB_pos hκ
  have hmul : (∑' b : ℤ, gapW κ k b) * ENNReal.ofReal D0 ≤
      ENNReal.ofReal (rowGapB κ) * ENNReal.ofReal D0 :=
    mul_le_mul' (row_sum_le κ hκ k) (le_refl (ENNReal.ofReal D0))
  rw [← ENNReal.ofReal_mul hrb.le] at hmul
  have hsum : (∑' b : ℤ, binsChainF κ D0 j k b) =
      (∑' b : ℤ, gapW κ k b) * ENNReal.ofReal D0 := by
    simp only [binsChainF, binsChainM]
    rw [ENNReal.tsum_mul_right]
  rw [hsum]
  exact le_trans hmul (le_of_eq (by rfl))

lemma binsRowA_pos {κ D0 : ℝ} (hκ : 0 < κ) (hD0 : 0 < D0) :
    0 < binsRowA κ D0 :=
  mul_pos (rowGapB_pos hκ) hD0

lemma bins_chainProd_lintegral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
    (hM : MarkedClocks α P N M) {w d : Time} {KZ C₀ v0 t₀ : ℝ} {ht₀ : 0 < t₀}
    {B : ℝ → ℝ} {θ z Wp Kpen Cz cz : ℝ}
    (hCz : 0 < Cz) (hcz : 0 < cz) (hθ : 0 < θ) (hθcz : θ < cz)
    (hTail : ∀ (p : ℕ) (a : ℤ), ∀ h : ℝ, 1 ≤ h →
      P.real {ω | h < zRecVal KZ C₀ v0 B (zLab z Wp a) d
        (dyJ d t₀ ht₀) (modSlab (N ω) (marks (M ω)) (gridT w d p)
          (gridT w d p + d))} ≤ Cz * Real.exp (-(cz * h)))
    (m : ℕ) (prev : ℤ) (v : Fin m → ℤ) :
    (∫⁻ ω, (∏ j ∈ Finset.range m,
      binsFactorG w d KZ C₀ v0 t₀ ht₀ B θ z Wp Kpen (m - 1 - j)
        (pseq prev v j) (vfun v j)
        (modSlab (N ω) (marks (M ω)) (gridT w d (m - 1 - j))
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

end PhysicalModulus

end TetrominoDeposition.Cell
