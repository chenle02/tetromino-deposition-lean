/-
Le Chen. T:sh-order. Dyadic redraw errors summed over prices and times. Book, Chapter
20.
-/
module

public import TetrominoDeposition.Sh.Contacts.Expect
public import TetrominoDeposition.Cell.FixedCountAbsorb

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts}

/-- For each price and allowance the expected weight is measurable
up to a null set of observation times. -/
lemma mean_weight_ae (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (a : ℤ) (h : ℝ) (k : ℕ) :
    AEMeasurable (fun r : ℝ => ∫⁻ ω, weight (N ω) t A B a h k r.toNNReal ∂P)
      (volume.restrict (Ioc (0 : ℝ) (t : ℝ))) :=
  (weight_joint_ae hp hs hc t A B a h k).lintegral_prod_left'

/-- Apply E:sh-contacts-10 to each term of a countable mixture.
The coefficient k+1 stays outside the entire price sum until after
the exchange of the two countable sums. -/
lemma accumulate_eq (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (k : ℕ) (q : ℕ → ℝ≥0∞) (h : ℕ → ℝ) :
    (↑(k+1) : ℝ≥0∞) * (∑' a : ℤ, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∑' j : ℕ,
      q j * ∫⁻ ω, weight (N ω) t A B a (h j) k r.toNNReal ∂P) =
      ∑' j, q j * moment P N t A B (k+1) (h j) := by
  let μ := volume.restrict (Ioc (0 : ℝ) (t : ℝ))
  let f := fun (a : ℤ) (j : ℕ) (r : ℝ) =>
    ∫⁻ ω, weight (N ω) t A B a (h j) k r.toNNReal ∂P
  have hm (a : ℤ) (j : ℕ) : AEMeasurable (f a j) μ :=
    mean_weight_ae hp hs hc t A B a (h j) k
  have inner (a : ℤ) : (∫⁻ r, ∑' j, q j * f a j r ∂μ) =
      ∑' j, q j * ∫⁻ r, f a j r ∂μ := by
    rw [lintegral_tsum fun j => (hm a j).const_mul (q j)]
    exact tsum_congr fun j => lintegral_const_mul'' _ (hm a j)
  change (↑(k+1) : ℝ≥0∞) * (∑' a, ∫⁻ r, ∑' j, q j * f a j r ∂μ) = _
  rw [tsum_congr inner, tsum_comm, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [ENNReal.tsum_mul_left, moment_succ hp hs hc]
  exact mul_left_comm _ _ _

/-- A per-price and per-cut upper bound suffices. All interchanges use
only the expected weights on the right. No measurability of F is needed. -/
lemma accumulate_bad (hp : PathMaxima) (hs : ScoreMaxima) (hc : Clocks P N)
    (t : Time) (A B : Sources) (k : ℕ) {K D c η x : ℝ} (hK : 0 ≤ K)
    (F : ℤ → Time → Ω → ℝ≥0∞)
    (hF : ∀ (a : ℤ) (s : Time), 0 < s → s ≤ t →
      (∫⁻ ω, F a s ω ∂P) ≤ ∑' j : ℕ, (if x ≤ D * 2^j then
        ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) *
          (∫⁻ ω, weight (N ω) t A B a (D * 2^j) k s ∂P) else 0)) :
    (↑(k+1) : ℝ≥0∞) * (∑' a : ℤ, ∫⁻ r in Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω, F a r.toNNReal ω ∂P) ≤
      Cell.FixedCount.tail (moment P N t A B (k+1)) K D c η x := by
  let q := fun j : ℕ => if x ≤ D * 2^j then
    ENNReal.ofReal (K * Real.exp (-c * ((2 : ℝ)^j)^η)) else 0
  refine le_trans ?_ ((accumulate_eq hp hs hc t A B k q (fun j => D * 2^j)).trans ?_).le
  · refine mul_le_mul_right (tsum_le_tsum fun a => ?_) _
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have h := hF a r.toNNReal (Real.toNNReal_pos.mpr hr.1)
      (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    simpa only [q, ite_mul, zero_mul] using h
  · rw [Cell.FixedCount.tail, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [q]
    split
    · rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast,
        ENNReal.ofReal_mul hK, mul_assoc]
    · rw [zero_mul, mul_zero]

end TetrominoDeposition.Sh.Contacts
