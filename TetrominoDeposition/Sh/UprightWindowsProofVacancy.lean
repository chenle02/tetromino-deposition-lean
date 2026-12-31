/-
Le Chen. T:sh-order, I12e. Both predecessor steps at the vacancy and strict class
comparison. Adapted from Exchange.WindowsPrice. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofGain

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (entry)

variable {a j a' j' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {t fl : ℝ} {l : ℤ}

/-- The vacancy is read at x = 1 for a first launch and x = 0 for a second
launch, before choosing whether to shift left. One arriving class moves
for 3/4 and the other reaches x without a launch. -/
def site (second : Bool) (u w : ℝ) : ℤ :=
  if second then (if w + 3/4 > u then -1 else 0) else (if u + 3/4 > w then 1 else 0)

def leftBonus (second : Bool) : ℝ := if second then 0 else 3/4
def rightBonus (second : Bool) : ℝ := if second then 3/4 else 0

lemma vacancy_steps (second : Bool) (u w : ℝ) :
    Step 0 (site second u w) (leftBonus second) ∧ Step 1 (site second u w) (rightBonus second) := by
  cases second
  · have hv : site false u w = 1 ∨ site false u w = 1-1 := by
      simp only [site,Bool.false_eq_true,ite_false]; split_ifs <;> simp
    exact ⟨⟨1,hv,.inr ⟨0,by simp,.inr ⟨rfl,by simp,rfl⟩⟩⟩,⟨1,hv,.inl ⟨rfl,rfl⟩⟩⟩
  · have hv : site true u w = 0 ∨ site true u w = 0-1 := by
      simp only [site,ite_true]; split_ifs <;> simp
    exact ⟨⟨0,hv,.inl ⟨rfl,rfl⟩⟩,⟨0,hv,.inr ⟨1,by simp,.inr ⟨rfl,by simp,rfl⟩⟩⟩⟩

/-- Entries at a cut site with a continuation above the threshold. -/
lemma near_cut (n : Near t a a' h h') {i y : ℤ} {ρ : ℝ} (hs : Step i y ρ) {u : ℝ}
    (hu : a i = (u:WithBot ℝ)) (ht : t < u + (ρ+h y)) :
    ∃ u' : ℝ, a' i = (u':WithBot ℝ) ∧ u' + (ρ+h' y) = u + (ρ+h y) := by
  have := n i y ρ hs
  rw [hu,← WithBot.coe_add,← WithBot.coe_max,max_eq_left ht.le] at this
  cases k : a' i with
  | bot =>
    rw [k,WithBot.bot_add,max_eq_right bot_le,WithBot.coe_inj] at this
    exact absurd this ht.ne'
  | coe u' =>
    rw [k,← WithBot.coe_add,← WithBot.coe_max,WithBot.coe_inj] at this
    refine ⟨u',rfl,?_⟩
    rcases max_choice (u'+(ρ+h' y)) t with e | e <;> rw [e] at this
    · exact this.symm
    · exact absurd this ht.ne'

/-- A rival below an entry above the threshold stays below. -/
lemma near_rival (na : Near t a a' h h') (nj : Near t j j' h h') {i y : ℤ} {ρ : ℝ} (hs : Step i y ρ)
    {u : ℝ} (hu : a i = (u:WithBot ℝ)) (ht : t < u + (ρ+h y)) (hr : j i < a i) : j' i < a' i := by
  obtain ⟨u',hu',he⟩ := near_cut na hs hu ht
  by_contra hc
  rw [hu',not_lt] at hc
  obtain ⟨v',hv'⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe u').trans_le hc))
  rw [← hv',WithBot.coe_le_coe] at hc
  obtain ⟨v,hv,he'⟩ := near_cut nj.symm hs hv'.symm (by linarith)
  rw [hv,hu,WithBot.coe_lt_coe] at hr
  linarith

/-- One summand of the capped integrand, extended by zero off the price set. -/
def term (second : Bool) (L β : ℝ) (a j : ℤ → WithBot ℝ) (h : ℤ → ℝ) : ℝ :=
  let u := (entry a j 0).unbotD 0
  let w := (entry a j 1).unbotD 0
  if j 0 < a 0 ∧ a 1 < j 1 ∧ u + 3/4 ≠ w ∧ w + 3/4 ≠ u then
    min L (max (min (u + leftBonus second) (w + rightBonus second) + h (site second u w)
      - max (gain (if second then 1 else 0) a j h) (max 0 β - L)) 0)
  else 0

def core (L β : ℝ) (a j : ℤ → WithBot ℝ) (h : ℤ → ℝ) : ℝ :=
  term false L β a j h + term true L β a j h

end TetrominoDeposition.Sh.Upright.Windows
