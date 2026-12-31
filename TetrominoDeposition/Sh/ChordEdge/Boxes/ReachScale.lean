/-
Le Chen. P:sh-chord B1. A vanishing tail scale for a unit box and both reach directions. Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Travel
public import TetrominoDeposition.Sh.ReachTail

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time}

open scoped Topology Nat

def reachSize (r : ℝ) := 128 * Edge.bz 1 r.toNNReal

lemma reachSize_pos (hr : 0 < r) : 0 < reachSize r := by
  unfold reachSize
  exact mul_pos (by norm_num) (Edge.bz_pos one_pos (by rwa [Real.coe_toNNReal _ hr.le]))

lemma reachSize_limit : Tendsto reachSize atTop (𝓝 0) := by
  simpa only [mul_zero] using!
    ((Edge.bz_tendsto one_pos).comp Real.tendsto_toNNReal_atTop).const_mul (128:ℝ)

lemma exp_reach {r u : ℝ} (hr : 1 ≤ r) (hu : 0 < u) :
    Real.exp (-(1/16) * min ((u*r)^2/r) (u*r)) ≤
      Real.exp 1 * Real.exp (-(u * Real.sqrt r / 16)) := by
  have hr0 := zero_lt_one.trans_le hr
  have hs : Real.sqrt r ≤ r := by nlinarith [Real.sq_sqrt hr0.le]
  have he : (u*r)^2/r = (u * Real.sqrt r)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hr0.le]
    field_simp
  have hm : u * Real.sqrt r - 16 ≤ min ((u*r)^2/r) (u*r) := by
    rw [he]
    exact le_min (by nlinarith [sq_nonneg (u * Real.sqrt r - 1)])
      (by linarith [mul_le_mul_of_nonneg_left hs hu.le])
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

/-- The cardinality costs at most 2r, each endpoint costs 2, and we use both. -/
lemma reach_poly {r u : ℝ} (hr : 1 ≤ r) (hu : 0 < u) :
    8 * r * (Real.exp 1 * Real.exp (-(u * Real.sqrt r / 16))) ≤
      (reachSize r / u) ^ (2 * 40) := by
  have hr0 := zero_lt_one.trans_le hr
  have hs := Real.sqrt_pos.mpr hr0
  have h1 : 0 < (r.toNNReal : ℝ) := by rwa [Real.coe_toNNReal _ hr0.le]
  have ht := Edge.exp_neg_le (div_pos (mul_pos hu hs) (by norm_num : (0:ℝ) < 16))
  have he : (u * Real.sqrt r / 16)^80 = (u/16)^80 * r^40 := by
    rw [show u * Real.sqrt r / 16 = u / 16 * Real.sqrt r by ring,mul_pow]
    rw [show (80:ℕ) = 2 * 40 from rfl, pow_mul (Real.sqrt r),Real.sq_sqrt hr0.le]
  rw [he] at ht
  have hf : (0:ℝ) < (80 ! : ℝ) := by exact_mod_cast Nat.factorial_pos 80
  calc
    _ ≤ 8 * r * (Real.exp 1 * ((80 ! : ℝ) / ((u/16)^80 * r^40))) := by gcongr
    _ = 8 * 16^80 * (Real.exp 1 * (80 ! : ℝ) * r / r^40) / u^80 := by
      rw [div_pow]; field_simp
    _ ≤ 128^80 * (Real.exp 1 * (80 ! : ℝ) * r / r^40) / u^80 := by
      gcongr
      norm_num
    _ = _ := by
      rw [reachSize,div_pow,mul_pow,Edge.bz_pow one_pos h1,Real.coe_toNNReal _ hr0.le,one_mul]

lemma one_side (hμ : 0 < chordClock μ) (h : Inputs μ P N B) (hr : 1 ≤ r) {u : ℝ} (hu : 0 < u)
    (y : ℤ) {R : Counts → Marks → Time → ℤ → ℕ}
    (hR : R ∈ ({chordRight, chordLeft} : Set _)) :
    P.real {ω | u*r ≤ |(R (N ω) (B ω) (chordTime μ r) y : ℝ) - r|} ≤
      2 * (Real.exp 1 * Real.exp (-(u * Real.sqrt r / 16))) :=
  ((Reach.reach_bounds hμ h (zero_lt_one.trans_le hr) y hR).2.2.2 _
    (mul_pos hu (zero_lt_one.trans_le hr))).trans
    (mul_le_mul_of_nonneg_left (exp_reach hr hu) (by norm_num))

end TetrominoDeposition.Sh.ChordEdge.Boxes
