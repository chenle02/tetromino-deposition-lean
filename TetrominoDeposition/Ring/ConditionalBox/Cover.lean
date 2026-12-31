/-
Le Chen. Counting the starting intervals at one dyadic level. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalBox.Target

import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Box

open Graphical Lift Confined

/-- Each interval begins one small width after its predecessor. The extra interval
ensures coverage even when the right endpoint attains the upper bound on the grid index. -/
def binCount (D : ℝ) (j : ℕ) := ⌊2 * D * 2^j⌋₊ + 1

def binCentre (z D W w : ℝ) (i : ℕ) := z - D*W + i*w

lemma binCount_le {D : ℝ} (hd : 1 ≤ D) (j : ℕ) :
    (binCount D j : ℝ) ≤ 2*(2+D)*2^j := by
  rw [binCount, Nat.cast_add, Nat.cast_one]
  have hf := Nat.floor_le (show 0 ≤ 2 * D * 2^j by positivity)
  have h : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  linarith only [hf,h]

lemma bin_cover {D W w x z : ℝ} {j : ℕ} (hd : 1 ≤ D) (hw : 0 < w)
    (hr : W ≤ 2^j * w) (hx : |x-z| ≤ D*W) :
    ∃ i ∈ Finset.range (binCount D j), |x - binCentre z D W w i| ≤ w := by
  let r := x - (z - D*W)
  have h0 : 0 ≤ r := by unfold r; linarith only [(abs_le.mp hx).1]
  have hr' : r / w ≤ 2 * D * 2^j := by
    apply (div_le_iff₀ hw).mpr
    unfold r
    linarith only [(abs_le.mp hx).2, mul_le_mul_of_nonneg_left hr (zero_le_one.trans hd)]
  refine ⟨⌊r/w⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hr')),?_⟩
  have hl := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg h0 hw.le))
  have hu := (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one (r/w))
  unfold r at hl hu ⊢
  unfold binCentre
  exact abs_le.mpr ⟨by linarith only [hl,hw], by linarith only [hu]⟩

end TetrominoDeposition.Ring.Box
