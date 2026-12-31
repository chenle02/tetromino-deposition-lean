/-
Le Chen. Numerical data and the two uses of the line join. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.PoissonEstimates

open Graphical Crossover

/-- Numerical choices made before the realization. -/
structure Data where
  α : unitInterval
  ha : 0 < (α : ℝ)
  B : ℝ → ℝ
  t₀ : ℝ
  a : ℝ
  b : ℝ
  R : ℝ
  F : ℝ
  c : ℝ
  hr : Box.firstRatios B t₀ a R
  hab : a < b
  hb : b < 1/2
  hu : ∀ s t, t₀ ≤ s → s ≤ t → B t / B s ≤ R * (t/s)^b
  hF : 0 < F
  hc : 0 < c
  C : ℝ
  p : ℝ
  hC : 0 < C
  hp : 0 < p
  δ : ℝ
  t₁ : ℝ
  q : ℝ → ℝ
  hδ : 0 < δ
  hq : ∀ D, 1 ≤ D → 0 < q D

variable {Ω : Type*} [MeasurableSpace Ω]

structure Valid (d : Data) (P : Measure Ω) (N : Ω → Counts) (M : Ω → Cell.Bits) : Prop where
  hm : MarkedClocks d.α P N M
  pen : Box.fullPenalty P N M (Cell.velocity P N (Cell.marks ∘ M) 0) d.B d.t₀ d.F d.c
  join : Box.fullJoin P N M (Cell.velocity P N (Cell.marks ∘ M) 0) d.B 3 d.C d.p
  short : Box.lineShortfall P N M (Cell.velocity P N (Cell.marks ∘ M) 0) d.B d.δ d.t₁ d.q

lemma Valid.one {d : Data} {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Counts}
    {M : Ω → Cell.Bits} (h : Valid d P N M) :
    Box.fullJoin P N M (Cell.velocity P N (Cell.marks ∘ M) 0) d.B 1 d.C d.p := by
  intro t z y hy ht b I v
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (h.join t z y hy ht)
  intro ω bad good
  apply bad
  have sub : I ⊆ {x : ℤ | |(x:ℝ)-z| ≤ 3*b^2} := by
    intro x hx
    exact le_trans hx (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) (sq_nonneg b))
  exact fun x hx x' hx' => good x (sub hx) x' (sub hx')

end TetrominoDeposition.Ring.PoissonEstimates
