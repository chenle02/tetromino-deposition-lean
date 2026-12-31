module

public import TetrominoDeposition.Cell.DirectionSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time}
  {C c A η v h : ℝ} {B : ℝ → ℝ} {p : Budget C c A η} {y : ℤ}

def Exceptions (P : Measure Ω) (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (B : ℝ → ℝ)
    (t : Time) (C c : ℝ) :=
  ∀ u : ℝ, 1 ≤ u → ∀ y : ℤ, P.real (bad N M v B t y u) ≤ 2*C * Real.exp (-(c*u))

lemma miss_bound (hp : MarkedClocks α P N M) (ht : Exceptions P N M v B t C c)
    (hb : 0 < B t) (ho : Offset p (B t) h y) :
    P.real (miss N M v B t p h y) ≤ 3 * (η/32) := by
  have h₀ := ht p.D p.D1 y
  have h₁ : h*y ≤ η/32 * (p.H * B t) := by
    rw [← mul_assoc]
    exact ho.upper.trans (mul_le_mul_of_nonneg_right p.markov hb.le)
  have h₂ := diff_tail hp t (ho.pos hb) (mul_pos p.Hp hb) h₁
  apply (measureReal_union_le _ _).trans
  linarith [p.tail]

/-- The union estimate uses the two shifted flat outputs and both tilt
signs on the same clocks. No independence of these tests is required. -/
lemma probability (p : Budget C c A η) (hp : MarkedClocks α P N M)
    (ht : Exceptions P N M v B t C c) (hb : 1 ≤ B t)
    (hh : η < P.real (high N M t v (p.J/B t) (4*p.D*B t))) :
    η/2 ≤ P.real {ω | p.D / p.J * B t ^ 2 ≤ widthAt N M t (p.loss * B t) ω} := by
  let s := {ω | p.D / p.J * B t ^ 2 ≤ widthAt N M t (p.loss * B t) ω}
  have hu : P.real (high N M t v (p.J/B t) (4*p.D*B t)) ≤
      P.real s + P.real (trouble N M v B t p) := by
    refine le_trans (real_mono_ae ?_) (measureReal_union_le _ _)
    filter_upwards [search_event hp.1] with ω hw
    exact fun he => or_iff_not_imp_right.mpr (wide hw.1 hw.2 hb he)
  have hb' := zero_lt_one.trans_le hb
  have he : P.real (trouble N M v B t p) ≤ 8 * (η/32) := by
    refine (measureReal_union_le _ _).trans ((add_le_add
      (ht p.D p.D1 0) ((measureReal_union_le _ _).trans
        (add_le_add (miss_bound hp ht hb' (plus p hb))
          (miss_bound hp ht hb' (minus p hb))))).trans ?_)
    linarith [p.tail]
  change η/2 ≤ P.real s
  linarith [p.ep]

end TetrominoDeposition.Cell.Direction
