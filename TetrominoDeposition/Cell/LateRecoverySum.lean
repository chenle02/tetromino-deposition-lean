/-
Le Chen. The two-source site sum before integration. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateRecoveryEvents

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition

universe u

namespace LateBound

def factor (A h η : ℝ) : ℝ :=
  let d := (FixedCount.budget A h : ℝ)
  (2*d+1) + d * (A * Real.exp (A * h^(1-η))) * (2*d+1)

def kernel (A D c ω h : ℝ) (l : ℕ) : ℝ≥0∞ :=
  if h ≤ D * 2^l then ENNReal.ofReal A *
    ENNReal.ofReal (Real.exp (-c * (2:ℝ)^((l:ℝ) * (1-ω)))) else 0

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits} {t s : Time}

/-- The near charge uses the cut. The successful charge uses the
common winner. The exceptional charge keeps the same counted site. -/
lemma fixed_time (hc : MarkedClocks α μ N M) (hst : s ≤ t) {y : ℤ} (hy : 1 ≤ y)
    {a : ℤ} {h η ω A B D c : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ B) (hh : 1 ≤ h)
    (hr : LateSiteRecovery μ N M t s y a h η ω A B D c) :
    countAt μ N M t y a h s ≤
      ENNReal.ofReal (factor A h η) * μ (contactSet N M t s y a (B*h)) +
      ∑' l, kernel A D c ω h l * countAt μ N M t y a (D * 2^l) s := by
  let d := FixedCount.budget A h
  let k := fun w => cut (N w) (marks (M w)) t s y a
  let H := fun i => hitSet N M t s y a i
  let E := contactSet N M t s y a (B*h)
  let T := fun (j : Ω → ℤ) i => E ∩ {w | |i - j w| ≤ (d:ℤ)}
  let v := ENNReal.ofReal (A * Real.exp (A * h^(1-η)))
  let R := fun i l => kernel A D c ω h l * μ (H i (D * 2^l))
  obtain ⟨W, hw, _, per⟩ := hr
  have he : NullMeasurableSet E μ :=
    (event_null (near_local (B*h)) hc hst y hy a).congr (contact_eq hc hst y a _)
  have hk : ∀ i, NullMeasurableSet {w | |i - k w| ≤ (d:ℤ)} μ :=
    fun i => event_null (Φ := fun _ z _ => |i - z| ≤ (d:ℤ))
      (fun _ _ _ _ _ _ _ _ => Iff.rfl) hc hst y hy a
  have hw' : ∀ i, NullMeasurableSet {w | |i - W w| ≤ (d:ℤ)} μ :=
    fun i => hw.nullMeasurable (Set.to_countable {z : ℤ | |i-z| ≤ (d:ℤ)}).measurableSet
  have each : ∀ i, μ (H i h) ≤ μ (T k i) + d * (v * μ (T W i)) + ∑' l, R i l := by
    intro i
    obtain ⟨S, F, _, _, hcov, hs, hf⟩ := per i
    let far := {w | (d:ℤ) < |i - k w|}
    have hsub : H i h ⊆ T k i ∪ (far ∩ H i h) := by
      intro w hhit
      rcases le_or_gt |i - k w| (d:ℤ) with h₁ | h₁
      · exact Or.inl ⟨mono_contact (le_mul_of_one_le_left (by positivity) hb) N M t s y a hhit.1, h₁⟩
      · exact Or.inr ⟨h₁, hhit⟩
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    have eq : μ (far ∩ H i h) = μ ((⋃ q, S q) ∪ F) := measure_congr hcov
    rw [eq, add_assoc]
    refine add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add ?_ ?_))
    · refine (measure_iUnion_le S).trans ?_
      have b : ∀ q, μ (S q) ≤ v * μ (T W i) := fun q =>
        (hs q).trans (mul_le_mul_right (measure_mono (show far ∩ E ∩
          {w | |i - W w| ≤ (d:ℤ)} ⊆ T W i from fun _ h' => ⟨h'.1.2, h'.2⟩)) _)
      exact (tsum_le_tsum b).trans (by simp [tsum_fintype, d])
    · refine hf.trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun l => ?_
      unfold R kernel
      by_cases hl : h ≤ D * 2^l
      · simp only [hl, ite_true, mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (measure_mono inter_subset_right) _) _
      · simp [hl]
  rw [← hit_sum hc hst y hy a h]
  refine (tsum_le_tsum each).trans ?_
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
    window k E d he hk, window W E d he hw', tsum_comm (f := R)]
  refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
  · unfold factor v
    dsimp only
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (by positivity : 0 ≤ A)]
    simp only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * (FixedCount.budget A h:ℝ))
      zero_le_one, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat, ENNReal.ofReal_one]
    unfold d E
    ring
  · refine tsum_congr fun l => ?_
    unfold R H
    rw [ENNReal.tsum_mul_left, hit_sum hc hst y hy]

end LateBound

end TetrominoDeposition.Cell
