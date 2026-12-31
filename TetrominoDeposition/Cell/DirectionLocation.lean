module

public import TetrominoDeposition.Cell.DirectionDifference

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {t : Time}
  {v t₀ C c u : ℝ} {B : ℝ → ℝ} {y x q : ℤ}

def bad (N : Ω → Counts) (M : Ω → Bits) (v : ℝ) (B : ℝ → ℝ) (t : Time) (y : ℤ) (u : ℝ) :=
  {ω | u*B t < |scoreFromZero N (marks ∘ M) .output 0 y t ω - (t:ℝ)*v|} ∪
    intervalEvent N M v B t y u

lemma bad_bound (hp : MarkedClocks α P N M) (hpen : IntervalPenalty P N M v B t₀ C c)
    (ht : t₀ ≤ (t:ℝ)) (hu : 1 ≤ u)
    (hf : P.real {ω | u*B t < |scoreFromZero N (marks ∘ M) .output 0 0 t ω - (t:ℝ)*v|}
      ≤ C * Real.exp (-(c*u))) (y : ℤ) :
    P.real (bad N M v B t y u) ≤ 2*C * Real.exp (-(c*u)) := by
  let s := {x : ℝ | u*B t < |x - (t:ℝ)*v|}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (by fun_prop)
  have eq := (same_score (cell_inputs hp) .output 0 t y).measure_mem_eq hs
  apply (measureReal_union_le _ _).trans
  rw [two_mul,add_mul]
  exact add_le_add ((congrArg ENNReal.toReal eq).trans_le hf) (hpen t ht _ u hu)

omit [MeasurableSpace Ω] in
lemma outside {ω : Ω} (h : ω ∉ bad N M v B t y u) :
    |height (N ω) (marks (M ω)) t 0 y - (t:ℝ)*v| ≤ u*B t ∧
    ∀ x q : ℤ, q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y →
      (q:ℝ) - (t:ℝ)*v + |(x:ℝ) - y| / (2*B t) ≤ u*B t := by
  constructor
  · rw [ht_zero]
    exact le_of_not_gt fun hh => h (Or.inl hh)
  intro i k hi
  apply le_of_not_gt
  intro hh
  exact h (Or.inr ⟨0,bot_le,i,y,k,by simp [sq_nonneg],hi,by simpa using hh⟩)

omit [MeasurableSpace Ω] in
lemma displace {ω : Ω} (h : ω ∉ bad N M v B t y u) (hb : 0 < B t)
    (hw : q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y)
    {a : ℝ} (hl : height (N ω) (marks (M ω)) t 0 y ≤ (q:ℝ) + a * B t) :
    (t:ℝ)*v - q ≤ (u+a)*B t ∧ |(x:ℝ) - y| ≤ (4*u + 2*a) * B t ^ 2 := by
  obtain ⟨hf,hj⟩ := outside h
  have hd : (t:ℝ)*v - q ≤ (u+a)*B t := by linarith [(abs_le.mp hf).1]
  have hg := hj _ _ hw
  have he : |(x:ℝ) - y| / (2*B t) ≤ (2*u + a)*B t := by linarith
  refine ⟨hd, ((div_le_iff₀ (by positivity : 0 < 2*B t)).mp he).trans_eq ?_⟩
  ring

omit [MeasurableSpace Ω] in
lemma locate {ω : Ω} (h : ω ∉ bad N M v B t y u) (hb : 0 < B t)
    (hw : q ∈ weightsAt (N ω) (marks (M ω)) 0 t x y)
    (he : (q:ℝ) = height (N ω) (marks (M ω)) t 0 y) :
    |(x:ℝ) - y| ≤ 4*u * B t ^ 2 := by
  simpa only [mul_zero,add_zero] using (displace h hb hw (a := 0) (by simp [he])).2

end TetrominoDeposition.Cell.Direction
