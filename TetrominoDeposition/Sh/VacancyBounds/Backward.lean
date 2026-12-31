/- Le Chen. X3. Change of continuation under an insertion and the strict price interval. -/
module

public import TetrominoDeposition.Sh.VacancyBounds.Winners

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical NNReal

namespace TetrominoDeposition.Sh.Vacancy.Bounds

open Graphical Shells Anchor CuttingPlanarity

variable {D : Rows} {z i j : ℤ} {a d b u w : ℝ}

lemma up (D : Rows) (j i : ℤ) : D.H i ≤ backward j D.H i := by
  unfold backward
  split
  next e =>
    subst i
    apply le_max_of_le_left
    cases D.H j with
    | bot => exact bot_le
    | coe x => rw [← WithBot.coe_add,WithBot.coe_le_coe]; linarith
  exact le_rfl

lemma old_le_new {F : Scores} (h : Opt F D.H a) (k : Opt F (backward j D.H) u) :
    a ≤ u := by
  obtain ⟨i,hi⟩ := h.1
  have he := (add_le_add_right (up D j i) (F i)).trans (k.leAt i)
  change F i + D.H i = ↑a at hi
  rwa [hi,WithBot.coe_le_coe] at he

lemma step_le (hr : Ranges D z) (j : ℤ) (hi : |i-z| ≤ 1) :
    backward j D.H i ≤ ↑(1 + 2 * localVariation D z + height D i) := by
  unfold backward
  split
  next e =>
    subst j
    rw [max_le_iff,max_le_iff]
    have h (k : ℤ) (hk : |k-z| ≤ 2) :
        D.H k + (↑(1:ℝ) : WithBot ℝ) ≤ ↑(1 + 2 * localVariation D z + height D i) := by
      rw [hr.2.1,← WithBot.coe_add,WithBot.coe_le_coe]
      linarith only [close hr hk (hi.trans (by decide : (1:ℤ) ≤ 2))]
    rw [abs_le] at hi
    exact ⟨h _ (by rw [abs_le]; omega),h _ (by rw [abs_le]; omega),
      h _ (by rw [abs_le]; omega)⟩
  rw [hr.2.1,WithBot.coe_le_coe]
  linarith [(variation hr).1]

lemma inserted_slack {F : Scores} {m : ℝ} (h : Opt F D.H a) (hr : Ranges D z)
    (hi : |i-z| ≤ 1) (hp : Right F (backward j D.H) i m) :
    ∃ u : ℝ, F i = ↑u ∧ a - u - height D i ∈ Icc 0 (1 + 2 * localVariation D z) := by
  have he := hp.2.1
  obtain ⟨u,hu⟩ := WithBot.ne_bot_iff_exists.mp (show F i ≠ ⊥ by
    intro e; simp [e] at he)
  refine ⟨u,hu.symm,by linarith [opt_bound hr h hu.symm],?_⟩
  have hu' := add_le_add_right (step_le hr j hi) (F i)
  rw [he,← hu,← WithBot.coe_add,WithBot.coe_le_coe] at hu'
  linarith [old_le_new h hp.1]

lemma inserted_interval {m r : ℝ} (hr : Ranges D z)
    (ha : Right D.A (backward j D.H) z m)
    (hd : Right D.B (backward j D.H) (z+1) r) : Interval D z := by
  let H := backward j D.H
  have ne (i : ℤ) : H i ≠ ⊥ :=
    ne_bot_of_gt ((bot_lt_iff_ne_bot.mpr (show D.H i ≠ ⊥ by simp [hr.2.1])).trans_le (up D j i))
  have em : D.A z + H z = ↑m := ha.2.1
  have er : D.B (z+1) + H (z+1) = ↑r := hd.2.1
  apply interval_of_split (b := m-r)
  · apply (WithBot.add_le_add_iff_right (ne z)).mp
    rw [add_right_comm,em]
    apply (add_le_add_left (hd.1.leAt z) _).trans
    rw [← WithBot.coe_add,WithBot.coe_le_coe]
    linarith
  · apply (WithBot.add_lt_add_iff_right (ne (z+1))).mp
    rw [add_right_comm (D.B _) _ _,er,← WithBot.coe_add,show r + (m-r) = m by ring]
    exact ha.2.2 _ (by omega)
  · intro e
    simp [e] at em

end TetrominoDeposition.Sh.Vacancy.Bounds
