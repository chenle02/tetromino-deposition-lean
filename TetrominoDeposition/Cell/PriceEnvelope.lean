/-
Le Chen. Spatial differences at a fixed positive sticky fraction. Book, Chapter 14. For the
competing sources used here, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ScoreCentered
public import TetrominoDeposition.Cell.LimitGain

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

open scoped Topology Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {T : Time} {u b c d r x K L J C : ℝ} {m n j : ℕ} {y : ℤ}

lemma spread_mono (h : MarkedClocks α P N B) (T : Time) (u : ℝ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    siteSpread P N B T u j ≤ siteSpread P N B T u n := by
  induction n, hjn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hle ih =>
    refine ih.trans ?_
    unfold siteSpread
    rw [← hinge_zero h,← hinge_zero h,Nat.cast_succ]
    exact mul_le_mul_of_nonneg_left (hinge_increasing h T (by omega) u 0) (by norm_num)

lemma price_envelope (h : MarkedClocks α P N B) (T : Time) (u b : ℝ) (j : ℕ) :
    let U := hinge P N B T j u b
    max (-b) 0 ≤ U ∧ U ≤ max (-b) 0 + siteSpread P N B T u j := by
  intro U
  let X := diffScore N B T j u
  obtain ⟨hi,he⟩ := diff_mean h T j u
  have hx : Integrable (fun ω => X ω-b) P := hi.sub (integrable_const _)
  have hu : Integrable (fun ω => max (X ω-b) 0) P := hx.pos_part
  constructor
  · refine max_le ?_ (integral_nonneg fun _ => le_max_right _ _)
    have hh := integral_mono hx hu fun ω => le_max_left (X ω-b) 0
    change (∫ ω, diffScore N B T j u ω-b ∂P) ≤ U at hh
    simpa only [integral_sub hi (integrable_const b),he,integral_const,
      probReal_univ,one_smul,zero_sub] using hh
  · have hc := integrable_const (μ:=P) (max (-b) 0)
    have hh := integral_mono hu (hc.add hi.abs) fun ω => show max (X ω-b) 0 ≤
        max (-b) 0 + |X ω| from max_le
        (by linarith [le_abs_self (X ω),le_max_left (-b) 0])
        (add_nonneg (le_max_right _ _) (abs_nonneg _))
    simp only [Pi.add_apply] at hh
    rw [integral_add hc hi.abs,integral_const,probReal_univ,one_smul] at hh
    exact hh

end Competition

end TetrominoDeposition.Cell
