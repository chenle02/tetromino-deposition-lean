/-
Le Chen. The mean score is close to its drift. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Graphical.Target

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace BiasBound

/-- A deficit that grows at most linearly is absorbed by the steps
of a ratio below two. -/
lemma iterate {D S : Time → ℝ} {r X : Time} {B : ℝ} (hr : 1 ≤ r) (hr' : (r:ℝ) < 2)
    (step : ∀ t, X ≤ t → 2*D t ≤ D (r*t) + S t/20)
    (scale : ∀ t, X ≤ t → S (r*t) ≤ 3/2*S t)
    (pos : ∀ t, X ≤ t → 0 ≤ S t)
    (crude : ∀ t, X ≤ t → D t ≤ B*t) :
    ∀ t, X ≤ t → D t ≤ S t/10 := by
  have run : ∀ n : ℕ, ∀ t, X ≤ t → D t ≤ S t/10 + B*t*((r:ℝ)/2)^n := by
    intro n
    induction n with
    | zero =>
        intro t ht
        rw [pow_zero,mul_one]
        linarith only [crude t ht,pos t ht]
    | succ n ih =>
        intro t ht
        have hn := ih (r*t) (ht.trans (le_mul_of_one_le_left t.coe_nonneg hr))
        rw [NNReal.coe_mul] at hn
        have he : B*((r:ℝ)*t)*((r:ℝ)/2)^n = 2*(B*t*((r:ℝ)/2)^(n+1)) := by ring
        linarith only [hn,he,step t ht,scale t ht]
  intro t ht
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ (r:ℝ)/2) (by linarith only [hr'] : (r:ℝ)/2 < 1)
  have hl' := (hl.const_mul (B*(t:ℝ))).const_add (S t/10)
  rw [mul_zero,add_zero] at hl'
  exact ge_of_tendsto' hl' (fun n => run n t ht)

end BiasBound

end TetrominoDeposition.Cell
