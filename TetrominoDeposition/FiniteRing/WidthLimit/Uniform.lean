/-
Le Chen. T:width-limit. Uniform decay of the variance on bounded time intervals. Book, Chapter
6.
-/
module

public import TetrominoDeposition.FiniteRing.WidthLimit.Spatial
public import TetrominoDeposition.Ring.ComparisonClosure
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace TetrominoDeposition.FiniteRing.Limit

open Graphical LineVariance TetrominoDeposition.Ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {μ : Measure Mark} [IsProbabilityMeasure μ] {N : Ω → Counts} {B : Ω → Marks}

/-- A sequence of exceptional times has a convergent subsequence. Along it,
the squared error about the limiting line moment bounds the variance. -/
lemma uniform_variance (h : Inputs μ P N B) (T : Time) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ s : Time, s ≤ T →
      variance (fun ω => avg q (board (k+9) (N ω) (B ω) s)) P < ε := by
  by_contra hf
  have bad (n : ℕ) : ∃ p : ℕ × Time, n ≤ p.1 ∧ p.2 ≤ T ∧
      ¬ variance (fun ω => avg q (board (p.1+9) (N ω) (B ω) p.2)) P < ε := by
    by_contra hn
    apply hf
    filter_upwards [eventually_ge_atTop n] with k hk
    intro s hs
    by_contra he
    exact hn ⟨(k,s), hk, hs, he⟩
  choose p hp using bad
  have hb (n : ℕ) : (p n).2 ∈ Icc (0 : Time) T := ⟨bot_le, (hp n).2.1⟩
  obtain ⟨t, -, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq (x := fun n => (p n).2) hb
  have hL : Tendsto (fun i => (p (φ i)).1 + 9) atTop atTop :=
    tendsto_atTop_mono (fun i => (hp (φ i)).1.trans (Nat.le_add_right _ 9)) hφ.tendsto_atTop
  have ha (i : ℕ) : Admissible ((p (φ i)).1 + 9) μ :=
    Transfer.fits_width (Nat.le_add_left 9 _) μ
  obtain ⟨i, hi⟩ := ((spatial h hL ha ht q).eventually (gt_mem_nhds hε)).exists
  change mse P (fun ω => avg q (board ((p (φ i)).1 + 9) (N ω) (B ω) (p (φ i)).2))
    (moment P N B t q) < ε at hi
  unfold mse at hi
  rw [square_center (avg_mem h (ha i) (p (φ i)).2 q)] at hi
  exact (hp (φ i)).2.2 ((le_add_of_nonneg_right (sq_nonneg _)).trans_lt hi)

end TetrominoDeposition.FiniteRing.Limit
