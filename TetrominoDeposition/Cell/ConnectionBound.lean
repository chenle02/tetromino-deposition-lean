/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.TrialRate
public import TetrominoDeposition.Cell.TrialSplit

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]

variable {u : ℝ} {side : EndFixed} {z : ℤ} {t T a : Time} {m : ℕ} {x y : ℤ} {g : Mark}

omit [IsProbabilityMeasure μ] in
lemma chance_bound (h : Inputs μ P N B) (hg : interacting g) (hp : 0 < μ.real {g}) :
    ∃ d : ℝ, 0 < d ∧ ∀ (m : ℕ) (x y : ℤ),
      chance P N B m x y ≤ Real.exp (|((x-y : ℤ) : ℝ)| - d*m) := by
  obtain ⟨hp₀,hp₁⟩ := trial_bounds h hp
  obtain ⟨d,hd,he⟩ := trial_rate hp₀ hp₁
  refine ⟨d,hd,?_⟩
  intro m
  induction m with
  | zero =>
    intro x y
    have hl : chance P N B 0 x y ≤ 1 :=
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    exact hl.trans (Real.one_le_exp_iff.mpr (by simp))
  | succ m ih =>
    intro x y
    by_cases eq : x = y
    · subst y
      exact (stay_free h m.succ x).trans (Real.exp_pos _).le
    obtain ⟨i,z,hs,had⟩ := move_anchor hg _ _ eq
    refine (missed_step h hs m y).trans ?_
    rw [← advance_decay he had m]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih z y) hp₀.le)
      (mul_le_mul_of_nonneg_left (ih x y) (sub_nonneg.mpr hp₁))

theorem connection_bound (h : Inputs μ P N B) (hμ : 0 < μ {g | interacting g}) :
    ConnectionBound P N B := by
  obtain ⟨g,hg,hp⟩ := interacting_atom hμ
  obtain ⟨d,hd,he⟩ := chance_bound h hg hp
  refine ⟨d,hd,fun a m x y => ?_⟩
  rw [miss_law h]
  exact he _ _ _

end TetrominoDeposition.Cell
