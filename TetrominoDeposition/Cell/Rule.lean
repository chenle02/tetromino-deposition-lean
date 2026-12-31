module

public import TetrominoDeposition.Cell.FlatTarget
public import TetrominoDeposition.Graphical.Row
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The finite catalogue fixes the possible moves and their rewards. -/
lemma cell_data (e : Bool) :
    footprint (cell e) = {0} ∧
    readers (cell e) = (if e then {-1,0,1} else {0}) ∧
    (∀ c ∈ readers (cell e), weight (cell e) 0 c = if c = 0 then 1 else 0) := by
  cases e <;> decide

lemma cell_rule : CellRule := by
  intro e
  obtain ⟨hf, hr, hw⟩ := cell_data e
  refine ⟨hf, hr, hw, ?_⟩
  intro h
  obtain ⟨⟨c, hc, he⟩, hm⟩ := raise_max (cell e) 0 h
  rw [hw c hc] at he
  have hb (d : ℤ) (hd : d ∈ readers (cell e)) :
      (h d : ℤ) + (if d = 0 then 1 else 0) ≤ raise (cell e) 0 h := by
    rw [← hw d hd]
    exact hm d hd
  have hm₀ := hb 0 (by rw [hr]; split <;> simp)
  unfold CellUpdate
  cases e
  · simp only [hr, Bool.false_eq_true, ite_false, Finset.mem_singleton] at hc
    subst c
    simp only [Bool.false_eq_true, ite_false, ite_true] at he ⊢
    omega
  · have hl := hb (-1) (by simp [hr])
    have hu := hb 1 (by simp [hr])
    simp [hr] at hc
    simp only [ite_true]
    rcases hc with rfl | rfl | rfl <;> norm_num at * <;> omega

lemma cover_iff {n : Counts} {b : Bits} {a : ℤ} {t : Time} :
    cover n (marks b) a t ↔ ring n a t := by
  constructor
  · rintro ⟨i, g, ⟨h, rfl⟩, ha⟩
    rw [marks, (cell_data _).1, Finset.mem_singleton, sub_eq_zero] at ha
    exact ha.symm ▸ h
  · intro h
    refine ⟨a, _, ⟨h, rfl⟩, ?_⟩
    simp [marks, (cell_data _).1]

end TetrominoDeposition.Cell
