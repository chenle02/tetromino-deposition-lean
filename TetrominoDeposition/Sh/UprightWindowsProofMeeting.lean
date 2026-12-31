/-
Le Chen. T:sh-order, I12e. Comparison of the two concrete insertion tests. Adapted from
Exchange.WindowsMeeting. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightWindowsProofTest

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Windows

open Shells
open Exchange (System sixOptions)

open Exchange.Windows (idle_iff runs_iff before_iff)

universe u

variable {s s' : System} {V : Pair} {A : Bool → ℝ} {H L t : ℝ} {l : ℤ}

/-- An ordinary winner gives a step at the cut of nonnegative normalized score. -/
lemma level_high (paths : UprightPaths.{u}) (hs : Admissible s) (l : ℤ) (J : Bool) (ht : t < 0) :
    ∃ i x ρ, Cross l i x ρ ∧ (t:WithBot ℝ) < level s 0 J i + ((ρ+cont s x:ℝ):WithBot ℝ) := by
  have hr := rest_pos hs
  obtain ⟨p,c,hp,he⟩ := idle_attained paths hs J
  obtain ⟨h1,h2⟩ := runs_iff.mp hp
  obtain ⟨h3,h4,h5⟩ := split_at (idle_iff.mp h1) (.inl rfl)
    (before_iff.mpr (show -s.cut.1 ≤ 0 by linarith [hs.time.1])) (before_iff.mpr hr.le)
  set i := p.site (before 0)
  have k1 := le_arrival paths hs h2 h3
  have k2 := le_exit paths hs h4
  rw [WithBot.coe_le_coe] at k2
  refine ⟨i,i,if i = l then 1 else 0,.inl ⟨rfl,rfl⟩,?_⟩
  have h0 : (0:ℝ) ≤ if i = l then 1 else 0 := by split_ifs <;> norm_num
  cases k : arr s J i with
  | bot => rw [k] at k1; exact absurd (le_bot_iff.mp k1) WithBot.coe_ne_bot
  | coe v =>
    rw [k,WithBot.coe_le_coe] at k1
    rw [level,k,← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_lt_coe]
    linarith

/-- The inserted tests agree. -/
lemma Match.meets (h : Match s s' V L A H) (paths : UprightPaths.{u}) (hl : l = 0 ∨ l = 1) :
    Meets (arr s' true) (arr s' false) (cont s') l ↔
      Meets (arr s true) (arr s false) (cont s) l := by
  have hL := h.pos
  have key (J : Bool) (i x : ℤ) (ρ : ℝ) : Top (arr s J) (cont s) l i x ρ ↔
      Top (arr s' J) (cont s') l i x ρ := by
    have := top_near (i := i) (x := x) (ρ := ρ) hl (level_near (t := -(3*L)) (β := 0) paths h (by linarith) J)
      (level_high paths h.good l J (by linarith))
    exact (top_const _).symm.trans (this.trans (top_const _))
  unfold Meets front back
  simp only [key]

/-- The count in the original units. -/
theorem Match.meeting (h : Match s s' V L A H) (paths : UprightPaths.{u}) : meeting s' = meeting s := by
  have key (l : ℤ) (hl : l = 0 ∨ l = 1) :
      Bar.insEvent s'.counts s'.hor.toNNReal s'.hor (uprightOffers s'.list) s'.cut (l+s'.cut.2) ↔
        Bar.insEvent s.counts s.hor.toNNReal s.hor (uprightOffers s.list) s.cut (l+s.cut.2) := by
    rw [insert_test paths h.good,insert_test paths h.good',h.meets paths hl]
  have k0 := key 0 (.inl rfl)
  have k1 := key 1 (.inr rfl)
  rw [zero_add,zero_add] at k0
  rw [add_comm 1,add_comm 1] at k1
  unfold TetrominoDeposition.Sh.Upright.Windows.meeting Bar.meetCount
  simp only [k0,k1]

end TetrominoDeposition.Sh.Upright.Windows
