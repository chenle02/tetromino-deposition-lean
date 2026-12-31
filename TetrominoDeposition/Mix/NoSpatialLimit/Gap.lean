/-
Le Chen. T:no-spatial-limit, Chapter 12. The same open-set lower bound handles both regimes.
For a bounded product it gives a positive gap probability and for a vanishing product it gives
the full open-set criterion for convergence.
-/
module

public import TetrominoDeposition.Mix.NoSpatialLimit.Clock
public import TetrominoDeposition.Mix.NoSpatialLimit.Poisson
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Mix.SpatialLimit

open Graphical (Time Counts)
open Cell (Bits)

variable {α : ℕ → unitInterval} {T : ℕ → Time} {τ : Time}

private lemma mass_negligible_loss (τ : Time)
    (hzero : Tendsto (fun n => (α n : ℝ) * (T n : ℝ)) atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun n => quietMass (α n) (T n * τ) k) atTop (𝓝 1) := by
  have h : Tendsto (fun n => -((α n : ℝ) * (↑(T n * τ) : ℝ))) atTop (𝓝 0) := by
    simpa only [NNReal.coe_mul, mul_assoc, zero_mul, neg_zero] using (hzero.mul_const (τ : ℝ)).neg
  simpa only [Function.comp_def, quietMass, Real.exp_zero, ENNReal.ofReal_one, one_pow] using
    ((ENNReal.continuous_pow k).tendsto _).comp
      (ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp h))

private lemma mass_positive (τ : Time) (hA : ∃ A : ℝ, ∀ n, (α n : ℝ) * (T n : ℝ) ≤ A)
    (k : ℕ) : 0 < liminf (fun n => quietMass (α n) (T n * τ) k) atTop := by
  obtain ⟨A, hA⟩ := hA
  have h : 0 < ENNReal.ofReal (Real.exp (-(A * (τ : ℝ)))) ^ k :=
    (pow_ne_zero k (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne').bot_lt
  refine h.trans_le (le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_))
  unfold quietMass
  apply pow_le_pow_left₀ bot_le
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  rw [NNReal.coe_mul, ← mul_assoc]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (hA n) τ.coe_nonneg)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {N : (n : ℕ) → Ω n → Counts} {B : (n : ℕ) → Ω n → Bits}
  {H : (n : ℕ) → Ω n → ℤ → Time → ℝ}

variable (ha : Tendsto (fun n => (α n : ℝ)) atTop (𝓝 0))
  (hT : Tendsto T atTop atTop) (hA : ∃ A : ℝ, ∀ n, (α n : ℝ) * (T n : ℝ) ≤ A)
  (hc : ∀ n, MarkedClocks (α n) (P n) (N n) (B n))
  (hp : ∀ n, LineHeights (P n) (N n) (B n) 0 (H n))

include ha hT hA hc hp

/-- A deterministic injection is chosen separately at each n. The comparison
measure depends on the size of the list alone. -/
lemma lowerOpen (τ : Time) {k : ℕ} (i : ℕ → Fin k ↪ ℤ) {G : Set (Fin k → ℝ)}
    (hG : IsOpen G) :
    liminf (fun n => quietMass (α n) (T n * τ) k) atTop *
        (Measure.pi fun _ : Fin k => gaussianReal 0 τ) G ≤
      liminf (fun n => P n {ω | (fun j =>
        (H n ω (i n j) (T n * τ) - (↑(T n * τ) : ℝ)) / √(T n : ℝ)) ∈ G}) atTop := by
  let W (n : ℕ) := ProbabilityMeasure.pi fun _ : Fin k => supported (α n) (T n) τ
  let γ := ProbabilityMeasure.pi fun _ : Fin k => (gaussianReal 0 τ).toProbabilityMeasure
  have hw : Tendsto W atTop (𝓝 γ) :=
    (ProbabilityMeasure.continuous_pi.tendsto _).comp
      (tendsto_pi_nhds.mpr fun _ => supportedLimit τ ha hT hA)
  have hgauss := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw hG
  refine (mul_le_mul_right hgauss _).trans (ENNReal.le_liminf_mul.trans ?_)
  refine liminf_le_liminf ?_
  exact Eventually.of_forall fun n =>
    domination (hc n) (hp n) (i n) (T n * τ)
      (fun y => (y - (↑(T n * τ) : ℝ)) / √(T n : ℝ)) hG.measurableSet

/-- In the smaller regime the cost of imposing no E vanishes. The lower bound
for every open set already determines weak convergence, including k = 0. -/
lemma movingSites (τ : Time)
    (hzero : Tendsto (fun n => (α n : ℝ) * (T n : ℝ)) atTop (𝓝 0))
    (k : ℕ) (i : ℕ → Fin k ↪ ℤ) :
    TendstoInDistribution (fun n ω (j : Fin k) =>
      (H n ω (i n j) (T n * τ) - (↑(T n * τ) : ℝ)) / √(T n : ℝ)) atTop id P
        (Measure.pi fun _ : Fin k => gaussianReal 0 τ) := by
  let X := fun (n : ℕ) (ω : Ω n) (j : Fin k) =>
    (H n ω (i n j) (T n * τ) - (↑(T n * τ) : ℝ)) / √(T n : ℝ)
  have hm (n) : Measurable (X n) :=
    Measurable.of_eval fun j => (((hp n).1 (i n j) _).sub measurable_const).div_const _
  refine ⟨fun n => (hm n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  refine tendsto_of_forall_isOpen_le_liminf' fun G hG => ?_
  change ((Measure.pi fun _ : Fin k => gaussianReal 0 τ).map id) G ≤
      liminf (fun n => (P n).map (X n) G) atTop
  simp only [Measure.map_id, Measure.map_apply (hm _) hG.measurableSet]
  have h := lowerOpen ha hT hA hc hp τ i hG
  rw [(mass_negligible_loss τ hzero k).liminf_eq, one_mul] at h
  exact h

/-- At any fixed positive threshold the normalized adjacent difference has
positive lower limiting tail probability. Subtracting any common c n cancels. -/
lemma gapPositive (hτ : 0 < τ) (c : ℕ → ℝ) (η : ℝ) (hη : 0 < η) :
    0 < liminf (fun n => P n {ω | η <
      |(H n ω 1 (T n * τ) - c n) / √(T n : ℝ) -
       (H n ω 0 (T n * τ) - c n) / √(T n : ℝ)|}) atTop := by
  let ij : Fin 2 ↪ ℤ :=
    ⟨fun j => j.val, fun a b h => Fin.ext (by
      change (a.val : ℤ) = b.val at h
      exact_mod_cast h)⟩
  let G := {x : Fin 2 → ℝ | η < |x 1 - x 0|}
  have hG : IsOpen G :=
    isOpen_lt continuous_const (show Continuous (fun x : Fin 2 → ℝ => |x 1 - x 0|) by fun_prop)
  have ne : G.Nonempty := by
    refine ⟨fun j => if j = 0 then 0 else η + 1, ?_⟩
    simp only [G, mem_ofPred_eq, one_ne_zero, ite_false, ite_true, sub_zero]
    rw [abs_of_pos (by positivity)]
    exact lt_add_one _
  have : Measure.IsOpenPosMeasure (gaussianReal 0 τ) :=
    (gaussianReal_absolutelyContinuous' 0 hτ.ne').isOpenPosMeasure
  have pos := hG.measure_pos (Measure.pi fun _ : Fin 2 => gaussianReal 0 τ) ne
  refine ((ENNReal.mul_pos (mass_positive τ hA 2).ne' pos.ne').trans_le
    (lowerOpen ha hT hA hc hp τ (fun _ => ij) hG)).trans_le ?_
  refine liminf_le_liminf ?_
  refine Eventually.of_forall fun n => measure_mono fun ω hw => ?_
  have eq : ∀ b : ℝ, (H n ω 1 (T n * τ) - b) / √(T n : ℝ) -
      (H n ω 0 (T n * τ) - b) / √(T n : ℝ) =
      (H n ω 1 (T n * τ) - c n) / √(T n : ℝ) -
      (H n ω 0 (T n * τ) - c n) / √(T n : ℝ) := by intro b; ring
  change η < |(H n ω 1 (T n * τ) - (↑(T n * τ) : ℝ)) / √(T n : ℝ) -
      (H n ω 0 (T n * τ) - (↑(T n * τ) : ℝ)) / √(T n : ℝ)| at hw
  rw [eq] at hw
  exact hw

end TetrominoDeposition.Mix.SpatialLimit
