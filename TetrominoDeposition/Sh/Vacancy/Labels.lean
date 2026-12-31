/- Le Chen. X1a. Pricing after a launch and the exceptional set. -/
module

public import TetrominoDeposition.Sh.Vacancy.Array

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy
open Graphical Shells Anchor

variable {D : Rows} {b : ℝ} {i j z : ℤ} {F H : Scores}

open Pair

lemma none_iff : label D b i = none ↔ combined D b i = ⊥ := by
  unfold label
  split_ifs <;> simp_all

lemma vacant (D : Rows) (b : ℝ) : Vacant (combined D b) (label D b) :=
  fun _ => none_iff.mp

lemma false_iff : label D b i = some false ↔ D.A i < D.B i + ↑b := by
  have hh : D.A i < D.B i + ↑b → combined D b i ≠ ⊥ := fun h =>
    ne_bot_of_gt ((bot_le.trans_lt h).trans_le (le_max_right _ _))
  unfold label
  split_ifs <;> simp_all

lemma true_iff : label D b i = some true ↔ D.B i + ↑b ≤ D.A i ∧ D.A i ≠ ⊥ := by
  rcases lt_or_ge (D.A i) (D.B i + ↑b) with h|h
  · rw [false_iff.mpr h]; simp [h.not_ge]
  simp [label,combined,h.not_gt,h]

lemma combined_update (D : Rows) (b : ℝ) (j : ℤ) :
    combined (update D j) b = launch j (combined D b) := by
  unfold combined update
  rw [launch_max,launch_add]

private def winner (x y : WithBot ℝ) : Option Bool :=
  if max x y = ⊥ then none else if x < y then some false else some true

private lemma keep {a d x y : WithBot ℝ} (ha : a ≤ x) (hd : d ≤ y)
    (he : max x y = max a d) (ht : x ≠ ⊥ → x ≠ y) : winner x y = winner a d := by
  unfold winner
  rw [he]
  rcases lt_or_ge a d with h|h
  · rw [max_eq_right h.le] at he
    have hy := le_antisymm ((le_max_right _ _).trans_eq he) hd
    have hx : x < y := lt_of_le_of_ne ((le_max_left _ _).trans_eq (he.trans hy.symm))
      fun e => ht (ne_bot_of_gt ((bot_le.trans_lt h).trans_le (hd.trans_eq e.symm))) e
    rw [ite_eq_left h,ite_eq_left hx]
  · rw [max_eq_left h] at he
    have hy := (le_max_right _ _).trans (he.le.trans ha)
    rw [ite_eq_right h.not_gt,ite_eq_right hy.not_gt]

private lemma plus (x y : WithBot ℝ) :
    winner (x + ↑(1:ℝ)) (y + ↑(1:ℝ)) = winner x y := by
  cases x <;> cases y <;> simp [winner,-WithBot.coe_one,← WithBot.coe_add]

lemma label_update (hb : b ∉ exceptions D) (j : ℤ) :
    label (update D j) b = launchLab j (combined D b) (label D b) := by
  funext i
  have ht : (update D j).A i ≠ ⊥ → (update D j).A i ≠ (update D j).B i + ↑b :=
    fun h e => hb (.inr ⟨j,i,h,e⟩)
  have he := congrFun (combined_update D b j) i
  change winner (launch j D.A i) (launch j D.B i + ↑b) = _
  unfold launchLab
  by_cases e : i = j
  · subst i
    rw [launch, launch, ite_eq_left rfl, ite_eq_left rfl, add_right_comm (D.B j), plus,
      ite_eq_right (show ¬(j = j-1 ∨ j = j+1) by omega)]
    rfl
  by_cases hn : i = j-1 ∨ i = j+1
  · rw [ite_eq_left hn]
    simp only [launch,e,hn,ite_true,ite_false] at he
    split
    next h =>
      refine Eq.trans (keep ?_ ?_ ?_ ht) (plus (D.A j) (D.B j + ↑b))
      · simp only [launch,e,hn,ite_true,ite_false]; exact le_max_right _ _
      · rw [add_right_comm]
        exact add_le_add_left (by simp only [launch,e,hn,ite_true,ite_false]; exact le_max_right _ _) _
      · rw [max_add_add_right]
        exact he.trans (max_eq_right h.le)
    next h =>
      refine keep ?_ ?_ (he.trans (max_eq_left (le_of_not_gt h))) ht
      · simp only [launch,e,hn,ite_true,ite_false]; exact le_max_left _ _
      · exact add_le_add_left (by simp only [launch,e,hn,ite_true,ite_false]; exact le_max_left _ _) _
  simp only [launch,e,hn,ite_false]
  rfl

end TetrominoDeposition.Sh.Vacancy
