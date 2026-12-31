/-
Le Chen. The counted time is a contact of the changed field. Book, Chapter 15. The clocks
after s₁ are the old ones, so the cut at s is the old one, and both sides of it reach the
raised total.
-/
module

public import TetrominoDeposition.Cell.ContactRaise

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.ContactAgain

open Graphical IncrementSupply Competition ContactRaise

variable {n n' : Counts} {B B' : Bits} {s s₁ w t : Time} {y a : ℤ} {h E G : ℝ}

/-- A path from x at s₁ to z at s that loses nothing carries the score along. -/
lemma rest_carry (hn : good n) (h₁ : s₁ ≤ s) {x z : ℤ}
    (hp : 0 ≤ passage n (marks B) s₁ s x z) : rest n (marks B) s₁ x ≤ rest n (marks B) s z := by
  have hz : lift 0 = 0 := congrArg (WithBot.some : ℝ → WithBot ℝ) Int.cast_zero
  have h0 : (0 : WithBot ℝ) ≤ right n (marks B) s s₁ z x :=
    hz.symm.le.trans (ContactStart.lift_mono hp)
  have := (le_add_of_nonneg_left h0).trans (PairedEnd.own_best hn h₁ (marks B) z x)
  exact WithBot.coe_le_coe.mp this

/-- The cut and the colours at s do not see the changed clocks. -/
lemma cut_same (hn : regular n) (hn' : regular n')
    (hA : SameAfter s (fieldOf n B) (fieldOf n' B')) :
    cut n' (marks B') t s y a = cut n (marks B) t s y a := by
  simp only [cut, isLeft, left, right, passage_same hn hn' hA]

/-- With the loss E down to s₁ and the gain G there, the time s is a contact of
the changed field, within its best score less the raised total. -/
theorem contact_again (hn : good n) (hn' : good n') (h₁ : s₁ ≤ s - w)
    (hA : SameAfter s₁ (fieldOf n B) (fieldOf n' B'))
    (hC : Contact n (marks B) t s y a h)
    (hx : fieldOf n B ∉ ContactWait.silentAt s w (cut n (marks B) t s y a))
    (e₀ : rest n (marks B) s (cut n (marks B) t s y a) ≤
      rest n (marks B) s₁ (cut n (marks B) t s y a) + E)
    (e₁ : rest n (marks B) s (cut n (marks B) t s y a + 1) ≤
      rest n (marks B) s₁ (cut n (marks B) t s y a) + E)
    (hG : rest n (marks B) s₁ (cut n (marks B) t s y a) + G ≤
      rest n' (marks B') s₁ (cut n (marks B) t s y a)) :
    Contact n' (marks B') t s y a
      (best n' (marks B') t y a - (best n (marks B) t y a - (h + E) + G)) := by
  have hsw : s₁ ≤ s := h₁.trans tsub_le_self
  have hAs := hA.later hsw
  have ej : ∀ i, joint n' (marks B') t s y a i = joint n (marks B) t s y a i := fun i => by
    simp only [joint, left, right, passage_same hn.1 hn'.1 hAs]
  -- both sites at s keep the raised score of the site k at s₁
  have r₀ : rest n' (marks B') s₁ (cut n (marks B) t s y a) ≤
      rest n' (marks B') s (cut n (marks B) t s y a) :=
    rest_carry hn' hsw (passage_stay hn' hsw)
  have r₁ : rest n' (marks B') s₁ (cut n (marks B) t s y a) ≤
      rest n' (marks B') s (cut n (marks B) t s y a + 1) := by
    refine rest_carry hn' hsw ?_
    rw [passage_same hn.1 hn'.1 hA]
    exact (ContactWait.wait_path hn hx).trans
      (ContactStart.earlier hn h₁ tsub_le_self _ _)
  have step : ∀ i, rest n (marks B) s i ≤ rest n (marks B) s₁ (cut n (marks B) t s y a) + E →
      rest n' (marks B') s₁ (cut n (marks B) t s y a) ≤ rest n' (marks B') s i →
      ((best n (marks B) t y a - h : ℝ) : WithBot ℝ) ≤ total n (marks B) t s y a i →
      ((best n (marks B) t y a - (h + E) + G : ℝ) : WithBot ℝ) ≤
        total n' (marks B') t s y a i := by
    intro i ho hr hle
    rw [total] at hle ⊢
    rw [ej]
    generalize joint n (marks B) t s y a i = U at hle ⊢
    cases U with
    | bot => exact absurd hle (by rw [WithBot.bot_add]; exact not_le.mpr (WithBot.bot_lt_coe _))
    | coe v =>
      rw [← WithBot.coe_add, WithBot.coe_le_coe] at hle ⊢
      linarith
  have hc := cut_same (t := t) (y := y) (a := a) hn.1 hn'.1 hAs
  unfold Contact
  rw [hc, sub_sub_cancel]
  exact ⟨step _ e₀ r₀ hC.1, step _ e₁ r₁ hC.2⟩

end TetrominoDeposition.Cell.ContactAgain
