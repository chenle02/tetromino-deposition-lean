/-
Le Chen. Finiteness and depth control of the single-source count. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedCountTarget
public import TetrominoDeposition.Cell.IncrementSupplyClosure

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply

universe u

namespace FixedCount

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {n : Counts} {s t : Time} {y : ℤ} {h : ℝ}

lemma reachable {b : Marks} {i : ℤ} (hi : i ∈ sites n b t s y h) :
    passage n b s t i y ≠ ⊥ := by
  intro e
  simp only [sites, mem_ofPred_eq, right, e] at hi
  change ((rest n b t y - h : ℝ) : WithBot ℝ) ≤ ⊥ + _ at hi
  rw [WithBot.bot_add] at hi
  exact not_le.mpr (WithBot.bot_lt_coe _) hi

lemma sites_finite (hn : good n) (hst : s ≤ t) (b : Marks) (y : ℤ) (h : ℝ) :
    (sites n b t s y h).Finite :=
  (starts_finite (b := b) (y := y) hn hst).subset fun _ hi => reachable hi

theorem sites_ae_finite (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) (h : ℝ) :
    ∀ᵐ w ∂μ, (sites (N w) (marks (M w)) t s y h).Finite :=
  (search_event hc.1).mono fun _ hw => sites_finite hw.1 hst _ y h

lemma moment_mono (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) (j : ℕ) :
    Monotone (moment μ N M t s y j) := by
  intro a b hab
  refine lintegral_mono_ae ?_
  filter_upwards [sites_ae_finite hc hst y b] with w hw
  refine pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (ncard_le_ncard ?_ hw)) j
  intro i hi
  exact (WithBot.coe_le_coe.mpr (sub_le_sub_left hab _)).trans hi

lemma count_depth (hn : good n) (hd : exactDepth n) (hst : s ≤ t) (b : Marks)
    (y : ℤ) (h : ℝ) :
    count n b t s y h ≤ 8 * scoreDepth n y ⟨(s,t),hst⟩ .output + 1 := by
  let d := scoreDepth n y ⟨(s,t),hst⟩ .output
  have hs : sites n b t s y h ⊆ Icc (y - 4 * (d : ℤ)) (y + 4 * (d : ℤ)) := by
    intro i hi
    obtain ⟨q, eq, _⟩ := optimal_weight hn hst (reachable hi)
    have hp : (i-y,q) ∈ choices n b y ⟨(s,t),hst⟩ .output := by
      simpa [choices, EndFixed.start, EndFixed.finish] using eq
    have hb : |i-y| ≤ 4 * (d : ℤ) := (bound_choice hn hd hp).1
    rw [abs_le] at hb
    rw [mem_Icc]
    omega
  refine (ncard_le_ncard hs (finite_Icc _ _)).trans ?_
  rw [Set.ncard_Icc, Int.card_Icc]
  change _ ≤ 8 * d + 1
  omega

/-- The bound is uniform in h at fixed t,s. It is independent of the recursion. -/
theorem moment_cap (hc : MarkedClocks α μ N M) (hst : s ≤ t) (y : ℤ) (j : ℕ) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ h, moment μ N M t s y j h ≤ K := by
  let D := fun w => scoreDepth (N w) y ⟨(s,t),hst⟩ .output
  let g := fun w => Real.exp ((j * 8 : ℝ) * D w)
  have hi : Integrable g μ := ((full_depth hc.1 y ⟨(s,t),hst⟩ .output).2.2.2.2 (j*8)).1
  refine ⟨ENNReal.ofReal (∫ w, g w ∂μ), ENNReal.ofReal_ne_top, fun h => ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun w => (Real.exp_pos _).le)]
  refine lintegral_mono_ae ?_
  filter_upwards [search_event hc.1] with w hw
  have hD : (count (N w) (marks (M w)) t s y h : ℝ) ≤ 8 * (D w : ℝ) + 1 := by
    exact_mod_cast count_depth hw.1 hw.2 hst (marks (M w)) y h
  have hE := pow_le_pow_left₀ (Nat.cast_nonneg _)
    (hD.trans (Real.add_one_le_exp _)) j
  rw [← Real.exp_natCast_mul, ← mul_assoc] at hE
  simpa only [ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
    ENNReal.ofReal_le_ofReal hE

end FixedCount

end TetrominoDeposition.Cell
