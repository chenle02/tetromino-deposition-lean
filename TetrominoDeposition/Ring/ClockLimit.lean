/-
Le Chen. Almost sure rate of the total launch clock on a finite ring.
-/
module

public import TetrominoDeposition.Ring.PoissonBounds
public import TetrominoDeposition.Ring.Last
public import TetrominoDeposition.Graphical.Regular
public import TetrominoDeposition.Cell.ClockMean
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.StrongLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

/-- A monotone path with an asymptotic rate at integer times has the same
rate at all times. The two integer observations bracketing t have ratio
to t tending to one. -/
lemma rate_of_nat_times {F : Time → ℝ} {c : ℝ} (hm : Monotone F)
    (h : Tendsto (fun n : ℕ => F n / n) atTop (𝓝 c)) :
    Tendsto (fun t : Time => F t / t) atTop (𝓝 c) := by
  have ht : Tendsto (fun t : Time => (t : ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  have compare (g : Time → ℕ) (hg : Tendsto g atTop atTop)
      (hc : Tendsto (fun t : Time => (g t : ℝ) / t) atTop (𝓝 1)) :
      Tendsto (fun t : Time => F (g t) / t) atTop (𝓝 c) := by
    have e := (h.comp hg).mul hc
    rw [mul_one] at e
    refine e.congr' ?_
    filter_upwards [hg.eventually (eventually_gt_atTop (0 : ℕ))] with t hgt
    have hn : (g t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hgt)
    change F (g t) / (g t : ℝ) * ((g t : ℝ) / (t : ℝ)) = F (g t) / (t : ℝ)
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn]
  have lo := compare (fun t => ⌊(t : ℝ)⌋₊) (tendsto_nat_floor_atTop.comp ht)
    (tendsto_nat_floor_div_atTop.comp ht)
  have hi := compare (fun t => ⌈(t : ℝ)⌉₊) (tendsto_nat_ceil_atTop.comp ht)
    (tendsto_nat_ceil_div_atTop.comp ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi ?_ ?_
  · intro t
    have hl : (⌊(t : ℝ)⌋₊ : Time) ≤ t := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.floor_le t.coe_nonneg
    exact div_le_div_of_nonneg_right (hm hl) t.coe_nonneg
  · intro t
    have hu : t ≤ (⌈(t : ℝ)⌉₊ : Time) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.le_ceil _
    exact div_le_div_of_nonneg_right (hm hu) t.coe_nonneg

/-- The total has independent unit increments with law Poisson L.
A single site observed through time L gives their common mean. -/
lemma total_limit (L : ℕ) [NeZero L] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts} (h : Clocks P N) :
    ∀ᵐ ω ∂P, Tendsto (fun t : Time => (total (sites L (N ω)) t : ℝ) / t)
      atTop (𝓝 (L : ℝ)) := by
  let K (ω : Ω) := total (sites L (N ω))
  let D (i : ℕ) (ω : Ω) := K ω (i+1 : ℕ) - K ω i
  let X (i : ℕ) (ω : Ω) := (D i ω : ℝ)
  have mK : Measurable K := (total_meas L).comp ((sites_meas L).comp h.1)
  have mD (i : ℕ) : Measurable (D i) := mK.eval.sub mK.eval
  have mc : Measurable (Nat.cast : ℕ → ℝ) := measurable_of_countable _
  have ht : Monotone (fun i : ℕ => (i : Time)) := fun _ _ hij => Nat.cast_le.mpr hij
  have hi : iIndepFun D P := (total_steps L h).nat ht
  have hd (i : ℕ) : HasLaw (D i) (poissonMeasure L) P := by
    have e : (L : Time) * (((i+1 : ℕ) : Time) - i) = L := by
      rw [Nat.cast_add, Nat.cast_one, add_tsub_cancel_left, mul_one]
    have law : HasLaw (D i) (poissonMeasure (L * (((i+1 : ℕ) : Time) - i))) P :=
      total_increment_law L h (ht (Nat.le_succ i))
    rwa [e] at law
  have hint : Integrable (X 0) P := (poisson_memLp (mD 0) (hd 0)).integrable one_le_two
  have hl : HasLaw (fun ω => N ω 0 L) (poissonMeasure L) P :=
    ⟨h.1.eval.eval.aemeasurable, Cell.total_law h 0 L⟩
  have he : (∫ ω, X 0 ω ∂P) = (L : ℝ) := by
    have hid : IdentDistrib (X 0) (fun ω => (N ω 0 L : ℝ)) P P :=
      ((hd 0).identDistrib hl).comp mc
    rw [hid.integral_eq, Cell.total_mean h 0 L, NNReal.coe_natCast]
  have hs := strong_law_ae_real X hint (fun _ _ hij => (hi.indepFun hij).comp mc mc)
    (fun i => ((hd i).identDistrib (hd 0)).comp mc)
  rw [he] at hs
  filter_upwards [regular_ae h, hs] with ω hn hw
  have hm : Monotone (K ω) := total_mono L hn
  have hz : K ω 0 = 0 := Finset.sum_eq_zero fun i _ => (hn i.val).1
  have eq (n : ℕ) : (∑ i ∈ Finset.range n, X i ω) = (K ω n : ℝ) := by
    have htelescope : (∑ i ∈ Finset.range n, D i ω) = K ω n - K ω ((0 : ℕ) : Time) :=
      Finset.sum_range_tsub (hm.comp ht) n
    change (∑ i ∈ Finset.range n, (D i ω : ℝ)) = _
    rw [← Nat.cast_sum, htelescope, Nat.cast_zero, hz, Nat.sub_zero]
  simp only [eq] at hw
  exact rate_of_nat_times (F := fun t => (K ω t : ℝ))
    (fun _ _ hst => Nat.cast_le.mpr (hm hst)) hw

end TetrominoDeposition.Ring
