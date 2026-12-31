/-
Copyright (c) 2026 Le Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Le Chen
-/
/-
Local port from Le Chen’s airy1-gumbel-lean, 3ede111e78e8b55f663a308de0329c5fede96eae,
contrib/Airy1GumbelContrib/FddMeasure/FredholmSeries.lean. Imports adapted to the Lean 4.37.1
module system. See PORT-NOTES.md and NOTICE.md. Only the estimates through line 257 are
retained. The coefficient and series are in FlatAiryDefs. Adjoint supplies the InnerProduct
scope.
-/
module

public import TetrominoDeposition.Goe.FlatAiryDefs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TetrominoDeposition.Goe.Airy1GumbelContrib.FredholmDet.Hadamard
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators InnerProduct InnerProductSpace Topology

namespace AiryFdd

/-- A tagged kernel vanishes when either coordinate is outside its open upper half-line. -/
def cutKernelSupported (I : Finset ℝ) (x : I → ℝ)
    (K : (I × ℝ) → (I × ℝ) → ℝ) : Prop :=
  ∀ p q, p.2 ≤ x p.1 ∨ q.2 ≤ x q.1 → K p q = 0

/-- Each active block has a continuous extension to the corresponding closed upper quadrant. -/
def cutKernelContinuous (I : Finset ℝ) (x : I → ℝ)
    (K : (I × ℝ) → (I × ℝ) → ℝ) : Prop :=
  ∀ i j : I, ∃ F : ℝ × ℝ → ℝ,
    ContinuousOn F (Set.Ici (x i) ×ˢ Set.Ici (x j)) ∧
      ∀ s t : ℝ, x i < s → x j < t → F (s, t) = K (i, s) (j, t)

/-- A uniform integrable envelope in the row coordinate on the active half-lines. -/
def cutKernelRowEnvelope (I : Finset ℝ) (x : I → ℝ)
    (K : (I × ℝ) → (I × ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : I × ℝ, x p.1 < p.2 → x q.1 < q.2 →
    |K p q| ≤ C * (1 + p.2 ^ 2)⁻¹

/-- The factorial in the Fredholm coefficients makes the Hadamard bounds summable. -/
theorem summable_hadamard_majorant {D : ℝ} (hD : 0 ≤ D) :
    Summable (fun n : ℕ => D ^ n * (n : ℝ) ^ ((n : ℝ) / 2) / n.factorial) := by
  let B : ℝ := 4 * D ^ 2 * Real.exp 1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg : Summable (fun n : ℕ => Real.exp (B / 2) * (1 / 2 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left _
  apply Summable.of_norm_bounded hg
  intro n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hf : 0 < (n.factorial : ℝ) := by positivity
  have hhalf : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ) ^ n := by
    rw [← Real.rpow_mul_natCast hn]
    rw [show (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = n by push_cast; ring]
    exact Real.rpow_natCast _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  calc
    (D ^ n * (n : ℝ) ^ ((n : ℝ) / 2) / n.factorial) ^ (2 : ℕ)
        = (D ^ 2) ^ n * ((n : ℝ) ^ n / n.factorial) / n.factorial := by
          rw [div_pow, mul_pow, hhalf, ← pow_mul, Nat.mul_comm n 2, pow_mul]
          ring
    _ ≤ (D ^ 2) ^ n * Real.exp (n : ℝ) / n.factorial := by
          gcongr
          exact Real.pow_div_factorial_le_exp _ hn n
    _ = (B ^ n / n.factorial) * (1 / 4 : ℝ) ^ n := by
          rw [show Real.exp (n : ℝ) = Real.exp 1 ^ n by
            rw [← Real.exp_nat_mul, mul_one]]
          dsimp [B]
          rw [mul_pow, mul_pow]
          calc
            (D ^ 2) ^ n * Real.exp 1 ^ n / n.factorial
                = ((4 : ℝ) ^ n * (D ^ 2) ^ n * Real.exp 1 ^ n / n.factorial) *
                    ((4 : ℝ) ^ n)⁻¹ := by
                      field_simp
            _ = _ := by rw [one_div, inv_pow]
    _ ≤ Real.exp B * (1 / 4 : ℝ) ^ n := by
          gcongr
          exact Real.pow_div_factorial_le_exp _ hB n
    _ = (Real.exp (B / 2) * (1 / 2 : ℝ) ^ n) ^ (2 : ℕ) := by
          rw [mul_pow, ← pow_mul, Nat.mul_comm n 2, pow_mul, ← Real.exp_nat_mul]
          congr 1 <;> norm_num <;> ring

/-- The degree-zero coefficient is the determinant of the empty matrix. -/
theorem kernelFredholmCoeff_zero {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) :
    kernelFredholmCoeff μ K 0 = 1 := by
  have hdet : (fun p : Fin 0 → X => Matrix.det (fun i j => K (p i) (p j))) =
      (fun _ => (1 : ℝ)) := by
    funext p
    exact Matrix.det_isEmpty
  unfold kernelFredholmCoeff
  rw [hdet, integral_const, measureReal_def, Measure.pi_univ]
  simp

/-- On an empty site space only the degree-zero Fredholm coefficient contributes. -/
theorem kernelFredholmSeries_of_isEmpty {X : Type*} [MeasurableSpace X] [IsEmpty X]
    (μ : Measure X) [SigmaFinite μ] (K : X → X → ℝ) :
    kernelFredholmSeries μ K = 1 := by
  unfold kernelFredholmSeries
  rw [tsum_eq_single 0]
  · simp [kernelFredholmCoeff_zero]
  · intro n hn
    let j : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have : IsEmpty (Fin n → X) := ⟨fun p => isEmptyElim (p j)⟩
    simp [kernelFredholmCoeff, integral_of_isEmpty]

/-- Hadamard's inequality in the form used for row-dominated kernel matrices. -/
theorem norm_det_le_of_row_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i) (hA : ∀ i j, ‖A i j‖ ≤ g i) :
    ‖A.det‖ ≤ (n : ℝ) ^ ((n : ℝ) / 2) * ∏ i, g i := by
  let rows (i : Fin n) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (A i)
  let basis := EuclideanSpace.basisFun (Fin n) ℝ
  have hmat : (Matrix.of fun i j : Fin n => inner ℝ (rows i) (basis j)) = A := by
    ext i j
    rw [Matrix.of_apply, EuclideanSpace.inner_basisFun_real]
  have hdet := HilbertSchmidt.Hadamard.crossGram_det_bound_fin (𝕜 := ℝ) rows basis
  rw [hmat] at hdet
  have hbasis (j : Fin n) : ‖basis j‖ = 1 := basis.orthonormal.norm_eq_one j
  simp only [hbasis, Finset.prod_const_one, mul_one] at hdet
  have hrow (i : Fin n) : ‖rows i‖ ≤ Real.sqrt (n : ℝ) * g i := by
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (hg i), ← Real.sqrt_mul (Nat.cast_nonneg n)]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _j : Fin n, g i ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2
      _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∏ i, ‖rows i‖ := hdet
    _ ≤ ∏ i, Real.sqrt (n : ℝ) * g i :=
      Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hrow i)
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
        show 1 / 2 * (n : ℝ) = (n : ℝ) / 2 by ring]

/-- A measurable kernel's finite determinant integrand is measurable on the product space. -/
theorem measurable_kernelFredholmIntegrand {X : Type*} [MeasurableSpace X]
    {K : X → X → ℝ} (hK : Measurable (fun p : X × X => K p.1 p.2)) (n : ℕ) :
    Measurable (fun p : Fin n → X => Matrix.det (fun i j => K (p i) (p j))) := by
  change Measurable (fun p : Fin n → X => (Matrix.of fun i j => K (p i) (p j)).det)
  simp only [Matrix.det_apply]
  apply Finset.measurable_sum _
  intro permutation _
  apply Measurable.const_smul
  apply Finset.measurable_prod _
  intro i _
  change Measurable (fun p : Fin n → X => K (p (permutation i)) (p i))
  have hpair : Measurable (fun p : Fin n → X => (p (permutation i), p i)) :=
    (measurable_pi_apply (permutation i)).prodMk (measurable_pi_apply i)
  exact hK.comp hpair

/-- For each degree, the Hadamard envelope is an integrable product of the row bounds. -/
theorem integrable_kernelFredholmIntegrand {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {K : X → X → ℝ} {g : X → ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2)) (hg : Integrable g μ)
    (hg0 : ∀ p, 0 ≤ g p) (hb : ∀ p q, ‖K p q‖ ≤ g p) (n : ℕ) :
    Integrable (fun p : Fin n → X => Matrix.det (fun i j => K (p i) (p j)))
      (Measure.pi (fun _ => μ)) := by
  have hprod : Integrable (fun p : Fin n → X => ∏ i, g (p i))
      (Measure.pi (fun _ => μ)) :=
    Integrable.fintype_prod (f := fun _ : Fin n => g) (fun _ => hg)
  refine (hprod.const_mul ((n : ℝ) ^ ((n : ℝ) / 2))).mono'
    (measurable_kernelFredholmIntegrand hK n).aestronglyMeasurable ?_
  exact ae_of_all _ fun p =>
    norm_det_le_of_row_bound (fun i j => K (p i) (p j)) (fun i => g (p i))
      (fun i => hg0 (p i)) (fun i j => hb (p i) (p j))

/-- The integral Hadamard envelope bounds the norm of the normalized coefficient. -/
theorem norm_kernelFredholmCoeff_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {K : X → X → ℝ} {g : X → ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2)) (hg : Integrable g μ)
    (hg0 : ∀ p, 0 ≤ g p) (hb : ∀ p q, ‖K p q‖ ≤ g p) (n : ℕ) :
    ‖kernelFredholmCoeff μ K n‖ ≤
      (∫ p, g p ∂μ) ^ n * (n : ℝ) ^ ((n : ℝ) / 2) / n.factorial := by
  let F : (Fin n → X) → ℝ := fun p => Matrix.det (fun i j => K (p i) (p j))
  let G : (Fin n → X) → ℝ := fun p => (n : ℝ) ^ ((n : ℝ) / 2) * ∏ i, g (p i)
  have hprod : Integrable (fun p : Fin n → X => ∏ i, g (p i))
      (Measure.pi (fun _ => μ)) :=
    Integrable.fintype_prod (f := fun _ : Fin n => g) (fun _ => hg)
  have hG : Integrable G (Measure.pi (fun _ => μ)) := hprod.const_mul _
  have hF := integrable_kernelFredholmIntegrand hK hg hg0 hb n
  have hbound : ‖∫ p, F p ∂(Measure.pi (fun _ => μ))‖ ≤
      ∫ p, G p ∂(Measure.pi (fun _ => μ)) :=
    (norm_integral_le_integral_norm _).trans <|
      integral_mono hF.norm hG fun p =>
        norm_det_le_of_row_bound (fun i j => K (p i) (p j)) (fun i => g (p i))
          (fun i => hg0 (p i)) (fun i j => hb (p i) (p j))
  unfold kernelFredholmCoeff
  rw [norm_mul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
  dsimp [G]
  rw [integral_const_mul, integral_fintype_prod_eq_pow, Fintype.card_fin]
  ring

/-- The degree-by-degree estimates yield an absolutely summable Fredholm series. -/
theorem summable_norm_kernelFredholmCoeff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {K : X → X → ℝ} {g : X → ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2)) (hg : Integrable g μ)
    (hg0 : ∀ p, 0 ≤ g p) (hb : ∀ p q, ‖K p q‖ ≤ g p) :
    Summable (fun n => ‖kernelFredholmCoeff μ K n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_kernelFredholmCoeff_le hK hg hg0 hb)
    (summable_hadamard_majorant (integral_nonneg (μ := μ) hg0))

/-- A uniform row envelope permits passage to the limit through the integrals and the
sum over Fredholm degrees. The hypothesis on tuples includes the diagonal entries. -/
theorem tendsto_kernelFredholmSeries_of_row_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SigmaFinite μ] {K : X → X → ℝ} {Kₙ : ℕ → X → X → ℝ}
    {g : X → ℝ}
    (hKₙ : ∀ m, Measurable (fun p : X × X => Kₙ m p.1 p.2))
    (hg : Integrable g μ) (hg0 : ∀ p, 0 ≤ g p)
    (hb : ∀ m p q, ‖Kₙ m p q‖ ≤ g p)
    (hlim : ∀ n : ℕ, ∀ᵐ p : Fin n → X ∂(Measure.pi (fun _ => μ)),
      ∀ i j, Tendsto (fun m => Kₙ m (p i) (p j)) atTop (𝓝 (K (p i) (p j)))) :
    Tendsto (fun m => kernelFredholmSeries μ (Kₙ m)) atTop (𝓝 (kernelFredholmSeries μ K)) := by
  unfold kernelFredholmSeries
  refine tendsto_tsum_of_dominated_convergence
    (summable_hadamard_majorant (integral_nonneg (μ := μ) hg0)) ?_ ?_
  · intro n
    apply Tendsto.const_mul
    unfold kernelFredholmCoeff
    apply Tendsto.const_mul
    let G : (Fin n → X) → ℝ := fun p => (n : ℝ) ^ ((n : ℝ) / 2) * ∏ i, g (p i)
    have hprod : Integrable (fun p : Fin n → X => ∏ i, g (p i))
        (Measure.pi (fun _ => μ)) :=
      Integrable.fintype_prod (f := fun _ : Fin n => g) (fun _ => hg)
    refine tendsto_integral_of_dominated_convergence G
      (fun m => (measurable_kernelFredholmIntegrand (hKₙ m) n).aestronglyMeasurable)
      (hprod.const_mul _) (fun m => ae_of_all _ fun p => ?_) ?_
    · exact norm_det_le_of_row_bound (fun i j => Kₙ m (p i) (p j)) (fun i => g (p i))
        (fun i => hg0 (p i)) (fun i j => hb m (p i) (p j))
    · filter_upwards [hlim n] with p hp
      change Tendsto (fun m => (Matrix.of fun i j => Kₙ m (p i) (p j)).det) atTop
        (𝓝 ((Matrix.of fun i j => K (p i) (p j)).det))
      simp only [Matrix.det_apply, Matrix.of_apply]
      apply tendsto_finsetSum
      intro σ _
      apply Tendsto.const_smul
      exact tendsto_finsetProd _ fun i _ => hp (σ i) i
  · exact Eventually.of_forall fun m n => by
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact norm_kernelFredholmCoeff_le (hKₙ m) hg hg0 (hb m) n
end AiryFdd
