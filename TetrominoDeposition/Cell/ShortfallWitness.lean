/-
Le Chen. Reading a path by countably many intervals. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.ShortfallTarget
public import TetrominoDeposition.Cell.AssociationTarget
public import TetrominoDeposition.Graphical.Selection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical

namespace Shortfall

variable {n : Counts} {b : Bits} {t s u : Time} {x y q i c : ℤ}
  {k : ℕ} {e : Bool} {X : ClockField} {a : ℝ} {w : Set Time} {cs : List ℤ}

def cut (r : ℚ) : Time := (r:ℝ).toNNReal

/-- A record can skip launches. Each link asks only for an increase
in one tagged count over a half-open interval with rational left end. -/
def witness (X : ClockField) : ℕ → Time → ℤ → ℤ → Prop
  | 0, _, _, q => q = 0
  | k+1, t, y, q => ∃ (e : Bool) (c : ℤ) (r : ℚ),
      c ∈ readers (cell e) ∧ cut r < t ∧ X (y,e) (cut r) < X (y,e) t ∧
        witness X k (cut r) (y+c) (q - weight (cell e) 0 c)

lemma witness_meas (k : ℕ) (t : Time) (y q : ℤ) :
    MeasurableSet {X | witness X k t y q} := by
  induction k generalizing t y q with
  | zero => simp only [witness]; exact MeasurableSet.const _
  | succ k ih =>
    simp only [witness]
    exact test_exists fun e => test_exists fun c => test_exists fun r =>
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        ((measurableSet_lt (show Measurable fun X : ClockField => X (y,e) (cut r) by fun_prop)
          (show Measurable fun X : ClockField => X (y,e) t by fun_prop)).inter
          (ih _ _ _)))

lemma witness_insert (p : Tag) (u : Time) (h : witness X k t y q) :
    witness (insertAt p u X) k t y q := by
  induction k generalizing t y q with
  | zero => exact h
  | succ k ih =>
    obtain ⟨e,c,r,hc,hr,hx,hh⟩ := h
    refine ⟨e,c,r,hc,hr,?_,ih hh⟩
    simp only [insertAt]
    split_ifs with h₁ h₂ h₂
    · omega
    · exact (h₂ ⟨h₁.1,h₁.2.trans hr.le⟩).elim
    · omega
    · simpa using hx

end Shortfall

end TetrominoDeposition.Cell
