/-
Le Chen. Proof of D9 of plan (c), for L:mix-cut-radii: a union bound over all dyadic radii.
The field with fresh clocks changes with the radius r, so one shell of length s has one
variable for each radius. After division by max(s/r, r/s)^κ their supremum still has an
exponential tail, with a constant that depends on κ only. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Shells.Variables.Bands
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Mix

open Shells.Variables (radius)

/-- The weight of the radius 2^j for a shell of length s. -/
def shellWeight (κ s : ℝ) (j : ℕ) : ℝ := max (s / radius j) (radius j / s) ^ κ

lemma one_le_shellWeight {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (j : ℕ) : 1 ≤ shellWeight κ s j := by
  have hr : 0 < radius j := by unfold radius; positivity
  refine Real.one_le_rpow ?_ hκ
  rcases le_total s (radius j) with h | h
  · exact ((one_le_div hs).mpr h).trans (le_max_right _ _)
  · exact ((one_le_div hr).mpr h).trans (le_max_left _ _)

/-- If 2^k ≤ s < 2^(k+1), the weight is at least (2^|j-k| / 2)^κ. -/
lemma weight_ge {κ s : ℝ} (hκ : 0 < κ) {k : ℤ} (h1 : (2:ℝ)^k ≤ s) (h2 : s < (2:ℝ)^(k+1)) (j : ℕ) :
    ((2:ℝ)^κ)^((j:ℤ)-k).natAbs / 2^κ ≤ shellWeight κ s j := by
  have hk : (0:ℝ) < 2^k := by positivity
  have hs : 0 < s := hk.trans_le h1
  have hr : (0:ℝ) < 2^j := by positivity
  have e : ((2:ℝ)^κ)^((j:ℤ)-k).natAbs / 2^κ = ((2:ℝ)^((j:ℤ)-k).natAbs / 2)^κ := by
    rw [Real.div_rpow (by positivity) (by norm_num),← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),← Real.rpow_mul (by norm_num),mul_comm]
  rw [e]
  refine Real.rpow_le_rpow (by positivity) ?_ hκ.le
  unfold radius
  rcases le_total k (j:ℤ) with h | h
  · refine le_trans ?_ (le_max_right _ _)
    have he : (2:ℝ)^((j:ℤ)-k).natAbs = 2^j / 2^k := by
      rw [← zpow_natCast,Int.natAbs_of_nonneg (by omega),zpow_sub₀ (by norm_num),zpow_natCast]
    rw [he,div_div,div_le_div_iff_of_pos_left hr (by positivity) hs]
    rw [zpow_add_one₀ (by norm_num)] at h2
    exact h2.le
  · refine le_trans ?_ (le_max_left _ _)
    have he : (2:ℝ)^((j:ℤ)-k).natAbs = 2^k / 2^j := by
      rw [← zpow_natCast,Int.natCast_natAbs,abs_of_nonpos (by omega),neg_sub,
        zpow_sub₀ (by norm_num),zpow_natCast]
    rw [he]
    refine (half_le_self (by positivity)).trans ?_
    exact div_le_div_of_nonneg_right h1 hr.le

/-- The sum over the radii, uniformly in the length of the shell. -/
theorem weight_sum {κ : ℝ} (hκ : 0 < κ) : ∃ G : ℝ, 1 ≤ G ∧ ∀ s : ℝ, 0 < s →
    Summable (fun j => Real.exp (1 - shellWeight κ s j)) ∧
      ∑' j, Real.exp (1 - shellWeight κ s j) ≤ G := by
  let c : ℝ := 2^κ
  have hc : 1 < c := Real.one_lt_rpow (by norm_num) hκ
  have hc0 : 0 < c := by linarith
  let q := Real.exp (-((c-1)/c))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (by linarith) hc0))
  let h : ℤ → ℝ := fun i => Real.exp (1 - 1/c) * q^i.natAbs
  have h0 (i) : 0 ≤ h i := by positivity
  have hh : Summable h := by
    refine Summable.mul_left _ (Summable.of_nat_of_neg ?_ ?_)
    · simpa using summable_geometric_of_lt_one hq0 hq
    · simpa using summable_geometric_of_lt_one hq0 hq
  refine ⟨max 1 (∑' i, h i),le_max_left _ _,fun s hs => ?_⟩
  obtain ⟨k,h1,h2⟩ := exists_mem_Ico_zpow hs (by norm_num : (1:ℝ) < 2)
  have hi : Function.Injective fun j : ℕ => (j:ℤ)-k := fun a b e => by
    have e : (a:ℤ)-k = b-k := e
    omega
  have hle (j : ℕ) : Real.exp (1 - shellWeight κ s j) ≤ h ((j:ℤ)-k) := by
    have k1 := weight_ge hκ h1 h2 j
    have k2 := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ c-1) ((j:ℤ)-k).natAbs
    rw [add_sub_cancel] at k2
    have k3 : (1 + (((j:ℤ)-k).natAbs:ℝ)*(c-1))/c ≤ shellWeight κ s j :=
      (div_le_div_of_nonneg_right k2 hc0.le).trans k1
    change _ ≤ Real.exp (1 - 1/c) * Real.exp (-((c-1)/c))^((j:ℤ)-k).natAbs
    rw [← Real.exp_natCast_mul,← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : (1 + (((j:ℤ)-k).natAbs:ℝ)*(c-1))/c = 1/c + (((j:ℤ)-k).natAbs:ℝ)*((c-1)/c) := by
      ring
    linarith
  have hs' : Summable fun j : ℕ => h ((j:ℤ)-k) := hh.comp_injective hi
  have hg := Summable.of_nonneg_of_le (fun j => (Real.exp_pos _).le) hle hs'
  refine ⟨hg,(hg.tsum_le_tsum hle hs').trans (le_trans ?_ (le_max_right _ _))⟩
  exact tsum_comp_le_tsum_of_inj hh h0 hi

/-- **One tail for all radii.** The variables V j may depend on the radius in any way. -/
theorem weighted_tail {κ : ℝ} (hκ : 0 < κ) : ∃ G : ℝ, 1 ≤ G ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (V : ℕ → Ω → ℝ)
      (F s : ℝ), 0 ≤ F → 0 < s →
      (∀ j y, 1 ≤ y → P.real {ω | y < V j ω} ≤ F * Real.exp (-y)) →
        ∀ y, 1 ≤ y → P.real {ω | ∃ j, y < V j ω / shellWeight κ s j} ≤ F * G * Real.exp (-y) := by
  obtain ⟨G,hG,hsum⟩ := weight_sum hκ
  refine ⟨G,hG,fun P _ V F s hF hs hV y hy => ?_⟩
  obtain ⟨h1,h2⟩ := hsum s hs
  have hw := one_le_shellWeight hκ.le hs
  have hj (j : ℕ) : P {ω | y < V j ω / shellWeight κ s j} ≤
      ENNReal.ofReal (F * Real.exp (-y) * Real.exp (1 - shellWeight κ s j)) := by
    have hw0 : 0 < shellWeight κ s j := by linarith [hw j]
    have e : {ω | y < V j ω / shellWeight κ s j} = {ω | y * shellWeight κ s j < V j ω} := by
      ext ω; exact lt_div_iff₀ hw0
    have k := hV j (y * shellWeight κ s j) (by nlinarith [hw j])
    rw [e,← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal (k.trans ?_)
    rw [mul_assoc,← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hF
    nlinarith [hw j]
  have hU : P {ω | ∃ j, y < V j ω / shellWeight κ s j} ≤
      ENNReal.ofReal (F * G * Real.exp (-y)) := by
    rw [show {ω | ∃ j, y < V j ω / shellWeight κ s j} =
      ⋃ j, {ω | y < V j ω / shellWeight κ s j} by ext; simp]
    refine (measure_iUnion_le _).trans ((tsum_le_tsum hj).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) (h1.mul_left _),tsum_mul_left]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ F * Real.exp (-y))
    linarith
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hU

end TetrominoDeposition.Mix
