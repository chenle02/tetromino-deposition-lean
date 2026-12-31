/-
Le Chen. Controlling the moment integral by a series over successive reward thresholds. Book,
Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalReturn.Target
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Ring.Returns

universe u

private lemma threshold_cover {Ω : Type*} (X : Ω → ℝ) {b q : ℝ}
    (hb : 0 < b) (hq : 0 < q) (ω : Ω) :
    ENNReal.ofReal (|X ω| ^ q) ≤ ENNReal.ofReal (b^q) +
      ∑' n : ℕ, {v | b * 4^n < |X v|}.indicator
        (fun _ => ENNReal.ofReal ((b * 4^(n+1))^q)) ω := by
  have hex : ∃ n : ℕ, |X ω| ≤ b * 4^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (|X ω| / b) (by norm_num : (1 : ℝ) < 4)
    exact ⟨n, ((div_le_iff₀ hb).mp hn.le).trans_eq (mul_comm _ _)⟩
  have h := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he, pow_zero, mul_one] at h
    exact (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h hq.le)).trans le_self_add
  | succ n =>
    have hn : ω ∈ {v | b * 4^n < |X v|} :=
      not_le.mp (Nat.find_min hex (by rw [he]; exact Nat.lt_succ_self n : n < Nat.find hex))
    rw [he] at h
    refine le_trans ?_ le_add_self
    refine le_trans ?_ (le_tsum _ n)
    rw [Set.indicator_of_mem hn]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (abs_nonneg _) h hq.le)

private lemma slice_value {b : ℝ} (hb : 0 < b) (q A r : ℝ) (n : ℕ) :
    (b * 4^(n+1))^q * (A * Real.exp (-(r*n))) =
      b^q * 4^q * A * ((4 : ℝ)^q * Real.exp (-r))^n := by
  rw [Real.mul_rpow hb.le (by positivity),
    ← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 4), pow_succ,
    show -(r*n) = (n : ℝ)*(-r) by ring, Real.exp_natCast_mul, mul_pow]
  ring

lemma dyadic_integral {q A r : ℝ} (hq : 0 < q) (hA : 0 < A) (hr : q * Real.log 4 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ) (b : ℝ), Measurable X → 0 < b →
      (∀ n : ℕ, P.real {ω | b * 4^n < |X ω|} ≤ A * Real.exp (-(r*n))) →
      (∫⁻ ω, ENNReal.ofReal (|X ω|^q) ∂P) ≤ ENNReal.ofReal (C * b^q) := by
  let z := (4 : ℝ)^q * Real.exp (-r)
  have hz : 0 < z := by unfold z; positivity
  have hz' : z < 1 := by
    rw [show z = Real.exp (Real.log 4 * q + -r) by
      rw [Real.exp_add, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]]
    exact Real.exp_lt_one_iff.mpr (by linarith only [hr])
  have hd := sub_pos.mpr hz'
  let C := 1 + 4^q * A * (1-z)⁻¹
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro Ω _ P _ X b hx hb ht
  let E (n : ℕ) := {ω | b * 4^n < |X ω|}
  let f (n : ℕ) := (E n).indicator (fun _ => ENNReal.ofReal ((b * 4^(n+1))^q))
  let g (n : ℕ) := b^q * 4^q * A * z^n
  have me (n : ℕ) : MeasurableSet (E n) := measurableSet_lt measurable_const (continuous_abs.measurable.comp hx)
  have mf (n : ℕ) : Measurable (f n) := measurable_const.indicator (me n)
  have hg (n : ℕ) : 0 ≤ g n := by unfold g; positivity
  have hs : HasSum g (b^q * 4^q * A * (1-z)⁻¹) :=
    (hasSum_geometric_of_lt_one hz.le hz').mul_left _
  have he : C * b^q = b^q + ∑' n, g n := by rw [hs.tsum_eq]; unfold C; ring
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal (b^q) + ∑' n, f n ω ∂P :=
      lintegral_mono (threshold_cover X hb hq)
    _ = ENNReal.ofReal (b^q) + ∑' n, ∫⁻ ω, f n ω ∂P := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
        lintegral_tsum fun n => (mf n).aemeasurable]
    _ ≤ _ := by
      rw [he, ENNReal.ofReal_add (by positivity) (tsum_nonneg hg),
        ENNReal.ofReal_tsum_of_nonneg hg hs.summable]
      refine add_le_add le_rfl (tsum_le_tsum fun n => ?_)
      unfold f
      rw [lintegral_indicator_const (me n), ← ofReal_measureReal,
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (mul_le_mul_of_nonneg_left (ht n)
        (show 0 ≤ (b * 4^(n+1))^q by positivity)).trans_eq (slice_value hb q A r n)

end TetrominoDeposition.Ring.Returns
