/-
Le Chen. Extra letters in a word: the height at a site rises by at least the number of extra
letters on the old maximizing path into that site. An extra letter at the current site of the
path gains one by staying; an old letter moves the path as the old heights dictate. Book,
Chapter 15. Words only.
-/
module

public import TetrominoDeposition.Cell.ReplayWords

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell.Competition

open Graphical

/-- The site of the old path just below an old letter z, when the path is at
y above it and the heights below it are g. -/
def pathBelow (z : Letter) (g : Profile ℝ) (y : ℤ) : ℤ :=
  if y = z.1 ∧ z.2 = true then
    if max (g (y - 1)) (g (y + 1)) ≤ g y + 1 then y
    else if g (y + 1) ≤ g (y - 1) then y - 1 else y + 1
  else y

/-- The number of marked letters of a marked word (latest first) on the path of
the unmarked word into y, from the heights h. -/
def extras : List (Letter × Bool) → Profile ℝ → ℤ → ℕ
  | [], _, _ => 0
  | (z, true) :: M, h, y => extras M h y + if z.1 = y then 1 else 0
  | (z, false) :: M, h, y => extras M h (pathBelow z ((keptOf M).foldr readRow h) y)

/-- One old letter: a surplus at the site below it is a surplus above it. -/
lemma row_below (z : Letter) (g f : Profile ℝ) (y : ℤ) (c : ℝ)
    (hf : g (pathBelow z g y) + c ≤ f (pathBelow z g y)) : readRow z g y + c ≤ readRow z f y := by
  unfold pathBelow at hf
  unfold readRow
  by_cases hy : y = z.1
  · by_cases hz : z.2 = true
    · rw [ite_eq_left ⟨hy, hz⟩] at hf
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_left hz, ite_eq_left hz]
      by_cases h1 : max (g (y - 1)) (g (y + 1)) ≤ g y + 1
      · rw [ite_eq_left h1] at hf
        rw [max_eq_left h1]
        exact le_trans (by linarith) (le_max_left _ _)
      · rw [ite_eq_right h1] at hf
        rw [not_le] at h1
        rw [max_eq_right h1.le]
        by_cases h2 : g (y + 1) ≤ g (y - 1)
        · rw [ite_eq_left h2] at hf
          rw [max_eq_left h2]
          exact hf.trans ((le_max_left _ _).trans (le_max_right _ _))
        · rw [ite_eq_right h2] at hf
          rw [not_le] at h2
          rw [max_eq_right h2.le]
          exact hf.trans ((le_max_right _ _).trans (le_max_right _ _))
    · rw [ite_eq_right (fun h => hz h.2)] at hf
      rw [ite_eq_left hy, ite_eq_left hy, ite_eq_right hz, ite_eq_right hz]
      linarith
  · rw [ite_eq_right (fun h => hy h.1)] at hf
    rw [ite_eq_right hy, ite_eq_right hy]
    exact hf

/-- One extra letter gains one at its site and loses nothing elsewhere. -/
lemma row_extra (z : Letter) (f : Profile ℝ) (y : ℤ) :
    f y + (if z.1 = y then (1 : ℝ) else 0) ≤ readRow z f y := by
  unfold readRow
  by_cases hy : y = z.1
  · rw [ite_eq_left hy.symm, ite_eq_left hy]
    by_cases hz : z.2 = true
    · rw [ite_eq_left hz]
      exact le_max_left _ _
    · rw [ite_eq_right hz]
  · rw [ite_eq_right (fun h => hy h.symm), ite_eq_right hy, add_zero]

/-- The height with the extra letters is at least the old height plus the
number of extra letters on the old path. -/
theorem fold_extras (M : List (Letter × Bool)) (h : Profile ℝ) (y : ℤ) :
    (keptOf M).foldr readRow h y + extras M h y ≤ (allOf M).foldr readRow h y := by
  induction M generalizing y with
  | nil => simp [keptOf, allOf, extras]
  | cons a M ih =>
    obtain ⟨z, e⟩ := a
    cases e with
    | true =>
      have hk : keptOf ((z, true) :: M) = keptOf M := by simp [keptOf]
      have ha : allOf ((z, true) :: M) = z :: allOf M := rfl
      rw [hk, ha, List.foldr_cons, extras]
      refine le_trans ?_ (row_extra z _ y)
      have := ih y
      push_cast
      split_ifs <;> linarith
    | false =>
      have hk : keptOf ((z, false) :: M) = z :: keptOf M := by simp [keptOf]
      have ha : allOf ((z, false) :: M) = z :: allOf M := rfl
      rw [hk, ha, List.foldr_cons, List.foldr_cons, extras]
      exact row_below z _ _ y _ (ih _)

/-! ### The old path -/

/-- The site at the bottom of the path of a word (latest first) into y, from
the heights h. -/
def pathEnd : List Letter → Profile ℝ → ℤ → ℤ
  | [], _, y => y
  | z :: W, h, y => pathEnd W h (pathBelow z (W.foldr readRow h) y)

/-- A surplus at the bottom of the path is a surplus at its top. -/
theorem fold_transfer (W : List Letter) (g f : Profile ℝ) (y : ℤ) (c : ℝ)
    (hf : g (pathEnd W g y) + c ≤ f (pathEnd W g y)) :
    W.foldr readRow g y + c ≤ W.foldr readRow f y := by
  induction W generalizing y with
  | nil => exact hf
  | cons z W ih => exact row_below z _ _ y c (ih _ hf)

/-- The path of a word passes through the path of its later part. -/
lemma pathEnd_append (U V : List Letter) (h : Profile ℝ) (y : ℤ) :
    pathEnd (U ++ V) h y = pathEnd V h (pathEnd U (V.foldr readRow h) y) := by
  induction U generalizing y with
  | nil => rfl
  | cons z U ih =>
    rw [List.cons_append, pathEnd, pathEnd, List.foldr_append, ih]

lemma pathBelow_near (z : Letter) (g : Profile ℝ) (y : ℤ) : |pathBelow z g y - y| ≤ 1 := by
  unfold pathBelow
  split_ifs <;> simp

lemma pathEnd_near (W : List Letter) (h : Profile ℝ) (y : ℤ) :
    |pathEnd W h y - y| ≤ W.length := by
  induction W generalizing y with
  | nil => simp [pathEnd]
  | cons z W ih =>
    have h1 := ih (pathBelow z (W.foldr readRow h) y)
    have h2 := pathBelow_near z (W.foldr readRow h) y
    rw [pathEnd, List.length_cons]
    rw [abs_le] at h1 h2 ⊢
    push_cast
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end TetrominoDeposition.Cell.Competition
