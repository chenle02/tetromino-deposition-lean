/-
Le Chen. T:sh-order, I12e. The cut with both rewards. Adapted from Exchange.WindowsPrice
and WindowsCut. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofBest
public import TetrominoDeposition.Exchange.WindowsNear

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (crossing crossing_finish crossing_across)

variable {i y : ℤ} {ρ t : ℝ} {a a' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ}

/-- One step at the cut from i to y with reward ρ, under one of the six options. -/
def Step (i y : ℤ) (ρ : ℝ) : Prop :=
  ∃ x, (y = x ∨ y = x-1) ∧ ((i = x ∧ ρ = 0) ∨
    ∃ l : ℤ, (l = 0 ∨ l = 1) ∧ ((i = x ∧ ρ = if x = l then 1 else 0) ∨
      (i = l ∧ (x = l-1 ∨ x = l+1) ∧ ρ = 3/4)))

/-- Two arrays have the same option scores above t. -/
def Near (t : ℝ) (a a' : ℤ → WithBot ℝ) (h h' : ℤ → ℝ) : Prop :=
  ∀ i y ρ, Step i y ρ →
    max (a i + ((ρ+h y:ℝ):WithBot ℝ)) (t:WithBot ℝ) =
      max (a' i + ((ρ+h' y:ℝ):WithBot ℝ)) (t:WithBot ℝ)

lemma Near.symm (n : Near t a a' h h') : Near t a' a h' h := fun i y ρ hs => (n i y ρ hs).symm

lemma crossing_pay (e d : Bool) (i : ℤ) {m : ℤ} (hm : m = -1 ∨ m = 0 ∨ m = 1) :
    pay (crossing e d i m) = if e then (if m = 0 then 1 else 3/4) else 0 := by
  have hw : ∀ j ∈ Graphical.readers (Cell.cell true),
      Graphical.weight (1,true) 0 j = if j = 0 then 4 else 3 := by decide
  rcases hm with rfl | rfl | rfl <;> cases e <;> cases d <;>
    simp [pay,crossing,Bar.historyReward,Bar.actionReward] <;>
    rw [hw _ (by rw [(Cell.cell_data true).2.1]; simp)] <;> norm_num

/-- Each step of the price comparison is a path across the cut under one of the six options. -/
lemma step_path (h : Step i y ρ) : ∃ o ∈ sixOptions, ∃ q : History,
    (∀ X, q.Across X o (before 0) (Shells.after 0)) ∧ q.start = i ∧ q.finish = y ∧
      pay q = ρ := by
  obtain ⟨x,hy,h⟩ := h
  obtain ⟨d,hd⟩ : ∃ d : Bool, y = x - (if d then 1 else 0) := by
    rcases hy with rfl | rfl
    exacts [⟨false,by simp⟩,⟨true,by simp⟩]
  rcases h with ⟨rfl,rfl⟩ | ⟨l,hl,h⟩
  · refine ⟨some (none,d),⟨none,d,rfl,.inl rfl⟩,crossing false d i 0,
      fun X => crossing_across X none false d i (by simp) (by simp),rfl,?_,?_⟩
    · rw [crossing_finish,hd]; simp
    · rw [crossing_pay _ _ _ (by simp)]; simp
  have hs : some (some l,d) ∈ sixOptions :=
    ⟨some l,d,rfl,by rcases hl with rfl | rfl <;> simp⟩
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,hx,rfl⟩
  · by_cases k : i = l
    · subst k
      refine ⟨_,hs,crossing true d i 0,fun X => crossing_across X _ true d i (by simp) (by simp),
        rfl,?_,?_⟩
      · rw [crossing_finish,hd]; simp
      · rw [crossing_pay _ _ _ (by simp)]; simp
    · refine ⟨_,hs,crossing false d i 0,
        fun X => crossing_across X _ false d i (by simp) (by simp [Ne.symm k]),rfl,?_,?_⟩
      · rw [crossing_finish,hd]; simp
      · rw [crossing_pay _ _ _ (by simp)]; simp [k]
  · refine ⟨_,hs,crossing true d i (x-i),
      fun X => crossing_across X _ true d i (by omega) (by simp),rfl,?_,?_⟩
    · rw [crossing_finish,hd]; simp
    · rw [crossing_pay _ _ _ (by omega)]
      have : ¬ (x - i = 0) := by omega
      simp [this]

end TetrominoDeposition.Sh.Upright.Windows
