/-
Le Chen. T:sh-order, I12e. Step maximizers for an inserted launch. Adapted from
Exchange.WindowsInsert and WindowsMeeting. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofShift
public import TetrominoDeposition.Exchange.WindowsMeeting

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (add_le_iff)

variable {a a' : ℤ → WithBot ℝ} {h h' : ℤ → ℝ} {t ρ : ℝ} {l i x : ℤ}

/-- One step at the inserted launch, from i to x with reward ρ. -/
def Cross (l i x : ℤ) (ρ : ℝ) : Prop :=
  (i = x ∧ ρ = if x = l then 1 else 0) ∨ (i = l ∧ (x = l-1 ∨ x = l+1) ∧ ρ = 3/4)

lemma Cross.step (hl : l = 0 ∨ l = 1) (h : Cross l i x ρ) : Step i x ρ :=
  ⟨x,.inl rfl,.inr ⟨l,hl,h⟩⟩

lemma Cross.near (h : Cross l i x ρ) : i-1 ≤ x ∧ x ≤ i+1 := by
  rcases h with ⟨h,-⟩ | ⟨h,h',-⟩ <;> omega

lemma cross_shift {z : ℤ} : Cross (l+z) i x ρ ↔ Cross l (i-z) (x-z) ρ := by
  have e1 : (x = l+z) ↔ (x-z = l) := by omega
  unfold Cross
  rw [show (i-z = x-z) ↔ i = x by omega,show (i-z = l) ↔ i = l+z by omega,
    show (x-z = l-1 ∨ x-z = l+1) ↔ (x = l+z-1 ∨ x = l+z+1) by omega]
  simp only [e1]

/-! ### Best steps at the cut -/

/-- The step from i to x has the best score among all steps at the launch l. -/
def Top (a : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l i x : ℤ) (ρ : ℝ) : Prop :=
  Cross l i x ρ ∧ a i ≠ ⊥ ∧ ∀ i' x' ρ', Cross l i' x' ρ' →
    a i' + ((ρ'+h x':ℝ):WithBot ℝ) ≤ a i + ((ρ+h x:ℝ):WithBot ℝ)

def front (a : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l : ℤ) : Set ℤ := {i | ∃ x ρ, Top a h l i x ρ}
def back (a : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l : ℤ) : Set ℤ := {x | ∃ i ρ, Top a h l i x ρ}

lemma top_const (c : ℝ) : Top (fun i => a i + (c:WithBot ℝ)) h l i x ρ ↔ Top a h l i x ρ := by
  have e (r y : WithBot ℝ) : r + (c:WithBot ℝ) + y = r + y + (c:WithBot ℝ) := add_right_comm _ _ _
  simp only [Top,e,add_le_iff]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  simp [WithBot.add_eq_bot]

lemma top_near_one (hl : l = 0 ∨ l = 1) (n : Near t a a' h h')
    (hw : ∃ i x ρ, Cross l i x ρ ∧ (t:WithBot ℝ) < a i + ((ρ+h x:ℝ):WithBot ℝ))
    (ht : Top a h l i x ρ) : Top a' h' l i x ρ ∧
      (t:WithBot ℝ) < a' i + ((ρ+h' x:ℝ):WithBot ℝ) := by
  obtain ⟨i0,x0,ρ0,hc0,h0⟩ := hw
  obtain ⟨h1,h2,h3⟩ := ht
  have hv := h0.trans_le (h3 _ _ _ hc0)
  have e1 := n _ _ _ (h1.step hl)
  rw [max_eq_left hv.le] at e1
  have hv' : (t:WithBot ℝ) < a' i + ((ρ+h' x:ℝ):WithBot ℝ) := by
    by_contra hc
    rw [max_eq_right (not_lt.mp hc)] at e1
    exact hv.ne' e1
  rw [max_eq_left hv'.le] at e1
  refine ⟨⟨h1,fun e => ?_,fun i' x' ρ' hc => ?_⟩,hv'⟩
  · rw [e,WithBot.bot_add] at hv'
    exact not_lt_bot hv'
  · have e2 := n _ _ _ (hc.step hl)
    rw [← e1]
    exact (le_max_left _ _).trans (e2.symm.trans_le (max_le (h3 _ _ _ hc) hv.le))

lemma top_near (hl : l = 0 ∨ l = 1) (n : Near t a a' h h')
    (hw : ∃ i x ρ, Cross l i x ρ ∧ (t:WithBot ℝ) < a i + ((ρ+h x:ℝ):WithBot ℝ)) :
    Top a h l i x ρ ↔ Top a' h' l i x ρ := by
  refine ⟨fun k => (top_near_one hl n hw k).1,fun k => (top_near_one hl n.symm ?_ k).1⟩
  obtain ⟨i0,x0,ρ0,hc0,h0⟩ := hw
  refine ⟨i0,x0,ρ0,hc0,?_⟩
  have e := n _ _ _ (hc0.step hl)
  rw [max_eq_left h0.le] at e
  by_contra hc
  rw [max_eq_right (not_lt.mp hc)] at e
  exact h0.ne' e

/-- The inserted test read off the arrays at the cut. -/
def Meets (a j : ℤ → WithBot ℝ) (h : ℤ → ℝ) (l : ℤ) : Prop :=
  IsGreatest (front a h l) 0 ∧ IsGreatest (front j h l) 1 ∧
    ∃ m, IsGreatest (back a h l) m ∧ IsGreatest (back j h l) m

end TetrominoDeposition.Sh.Upright.Windows
