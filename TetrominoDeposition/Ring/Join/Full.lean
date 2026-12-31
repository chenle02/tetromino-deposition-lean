/-
Le Chen. Joins, stage J4: the corollary `Box.fullJoin` from the L:tt-join clause `tt_join`.
Book, Chapter 16 (the fixed times 0 and l).

Take s = 0, r = t = l in `tt_join`: then r ≤ D t, t/2 ≤ r − s ≤ 2t, and the window
w = (0, l] lies between (0, l) and [0, l], so `Joined` gives a `Box.segment` on (0, l],
which is a `traceLine` on (0, l] (`Box.segment_ordinary`).
-/
module

public import TetrominoDeposition.Ring.Join.Union
public import TetrominoDeposition.Ring.DyadicBox.Layers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TetrominoDeposition.Ring.Join

open Graphical Cell Confined

universe w

variable {Ω : Type w} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}

/-- J4: `Box.fullJoin` from the L:tt-join clause, with the same constants C and k. -/
theorem full_join (hα : 0 < (α : ℝ)) (h : MarkedClocks α P N M) {v : ℝ} {B : ℝ → ℝ}
    {t₀ a b R : ℝ} (hR : Ratios B t₀ a b R) (hd : Directions.{w} α v B) {D : ℝ} (hD : 1 ≤ D) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ Box.fullJoin P N M v B D C p := by
  obtain ⟨C, k, hC, hk, hj⟩ := tt_join hα h hR hd hD
  refine ⟨C, k, hC, hk, ?_⟩
  intro l z u hu hl
  dsimp only
  refine le_trans (measureReal_mono ?_) (hj z u l hu hl)
  intro ω hω hall
  apply hω
  intro x hx y hy
  have hl0 : (0 : ℝ) ≤ l := l.coe_nonneg
  obtain ⟨q, V, hseg, hK⟩ := hall 0 l x y (by nlinarith) (by simp) (by simp; linarith)
    hx hy (Ioc 0 l) Ioo_subset_Ioc_self Ioc_subset_Icc_self
  rw [Box.segment_ordinary] at hseg
  refine ⟨q, V, subset_univ _, ?_, hseg⟩
  simp only [NNReal.coe_zero, sub_zero] at hK
  linarith

end TetrominoDeposition.Ring.Join
