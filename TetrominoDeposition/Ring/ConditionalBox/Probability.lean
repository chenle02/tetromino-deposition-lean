/-
Le Chen. Combining the time and space tests on each dyadic level. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.CellTest
public import TetrominoDeposition.Ring.ConditionalBox.Level
public import TetrominoDeposition.Ring.ConditionalBox.Tail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

/-- Test each cell at its own scale, keeping the displacement coefficient
of the original duration. -/
def tested (B : ℝ → ℝ) (s t : Time) (z D v H U : ℝ) (j i : ℕ)
    (n : Counts) (m : Cell.Bits) : Prop :=
  let T := (t:ℝ) - s
  let b := B T
  paid n m {x | |(x:ℝ)-z| ≤ D*b^2} v (1/(2*b))
    (grid s t j i) (grid s t j (i+1)) (H * (U + (j:ℝ)) * B (T / 2^j))

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Cell.Bits} {v : ℝ} {B : ℝ → ℝ}
  {t₀ a R A c : ℝ} {s t : Time}

lemma level_failure (hm : MarkedClocks α P N M) (hp : fullPenalty P N M v B t₀ A c)
    (hr : firstRatios B t₀ a R) (hA : 0 < A) {H : ℝ} (hH : 1 ≤ H) (hc : 8 ≤ c*H)
    (hst : s ≤ t) (ht : t₀ ≤ (t:ℝ)-s) (j : ℕ) (hl : t₀ ≤ ((t:ℝ)-s) / 2^j)
    (z D u : ℝ) (hd : 1 ≤ D) (hu : 1 ≤ u) :
    P.real (⋃ i ∈ Finset.range (2^j), {ω |
      ¬ tested B s t z D v H (u + Real.log (2+D)) j i (N ω) (M ω)}) ≤
        2*A * Real.exp (-u) * (1 / (2:ℝ))^j := by
  have h := level_charge hd hu hA hc j
  rw [← show ((2^j : ℕ) : ℝ) = 2^j by simp] at h
  refine le_trans (union_range_bound _ _ _ ?_) h
  intro i _
  have hst' := grid_mono s t j (Nat.le_succ i)
  have hlen := cell_duration hst j i
  obtain ⟨hb,hw⟩ := width_comparison hr ht hl
  have hz := test_parameter (log_parameter hu hd) hH j
  have test := cell_failure hm hp hst' (hlen.symm ▸ hl) (r:=B ((t:ℝ)-s)) z hd hz
    (j:=j) (by rw [hlen]; exact hr.2.2.2.1 _ hl) (by rw [hlen]; exact hb)
    (by rw [hlen]; exact hw)
  rw [hlen] at test
  exact test

lemma tests_failure (hm : MarkedClocks α P N M) (hp : fullPenalty P N M v B t₀ A c)
    (hr : firstRatios B t₀ a R) (hA : 0 < A) {H : ℝ} (hH : 1 ≤ H) (hc : 8 ≤ c*H)
    (hst : s ≤ t) (ht : t₀ ≤ (t:ℝ)-s) (k : ℕ) (hk : ∀ j ≤ k, t₀ ≤ ((t:ℝ)-s) / 2^j)
    (z D u : ℝ) (hd : 1 ≤ D) (hu : 1 ≤ u) :
    P.real (⋃ j ∈ Finset.range (k+1), ⋃ i ∈ Finset.range (2^j), {ω |
      ¬ tested B s t z D v H (u + Real.log (2+D)) j i (N ω) (M ω)}) ≤
        4*A * Real.exp (-u) := by
  refine (measureReal_biUnion_finset_le _ _).trans (le_trans ?_ (charge_sum hA u k))
  exact Finset.sum_le_sum fun j hj => level_failure hm hp hr hA hH hc hst ht j
    (hk j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) z D u hd hu

end TetrominoDeposition.Ring.Box
