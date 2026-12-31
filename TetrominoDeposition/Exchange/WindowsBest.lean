/-
Le Chen. The ordinary maxima differ by the entry and exit constants. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.WindowsTransfer
public import TetrominoDeposition.Cell.Stay

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Exchange.Windows

open Shells PriceSample
open Graphical (Counts good Time)

variable {n : Counts} {b : Cell.Bits} {hor : Time} {l : Ordered.Offers} {L H : ℝ}
  {A : Bool → ℝ} {J : Bool} {s s' : System} {V : WindowPair}

/-- Some path of the whole slab leaves each site. -/
lemma whole_exists (hn : good n) (i : ℤ) : ∃ p, Whole n b hor p ∧ p.start = i := by
  have hb : pval n b 0 hor i i ≠ ⊥ := by
    intro h
    have h0 : (0 : WithBot ℤ) ≤ Cell.passage n (Cell.marks b) 0 hor i i :=
      Cell.passage_stay hn bot_le
    obtain ⟨m,hm⟩ := WithBot.ne_bot_iff_exists.mp
      (ne_bot_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe (0:ℤ)) h0))
    unfold pval at h
    rw [← hm] at h
    exact WithBot.coe_ne_bot h
  obtain ⟨p,hp,-⟩ := pval_attained (s := 0) hn bot_le hb
  exact ⟨p,whole_iff.mpr hp.1,hp.2.1⟩

lemma mABot_ne (hn : good n) : mABot n b hor l ≠ ⊥ := by
  obtain ⟨p,hp,hi⟩ := whole_exists (b := b) (hor := hor) hn (l.site ⟨0,l.nonempty⟩)
  exact ne_bot_of_gt (lt_of_lt_of_le (WithBot.bot_lt_coe _) (le_mABot hn hp hi.symm))

/-- Both class maxima are present. -/
lemma top_ne (hs : s.Admissible) (J : Bool) : top s J ≠ ⊥ := by
  cases J with
  | true => exact mABot_ne hs.good
  | false =>
    change mJBot _ _ _ _ ≠ ⊥
    rw [← single_mABot]
    exact mABot_ne hs.good

lemma top_best (hs : s.Admissible) (J : Bool) : top s J = ((s.best J:ℝ):WithBot ℝ) :=
  best_eq (top_ne hs J)

lemma idle_six : (some (none,false) : ZeroOption) ∈ sixOptions := ⟨none,false,rfl,.inl rfl⟩

lemma runs_iff {o : ZeroOption} {p : History} {c : ℝ} : s.Runs o J p c ↔
    p.Across s.axis o (before (-s.cut.1)) (before s.rest) ∧ Offered s J p.start c := by
  cases J <;> exact Iff.rfl

/-- An ordinary path scores at most the class maximum. -/
lemma idle_le (hs : s.Admissible) {p : History} {c : ℝ}
    (hp : s.Runs (some (none,false)) J p c) : c + p.reward ≤ s.best J := by
  obtain ⟨h1,h2⟩ := runs_iff.mp hp
  have := le_top hs h2 ⟨idle_iff.mp h1,rfl,rfl⟩
  rw [top_best hs] at this
  exact WithBot.coe_le_coe.mp this

lemma idle_attained (hs : s.Admissible) (J : Bool) :
    ∃ p c, s.Runs (some (none,false)) J p c ∧ s.best J = c + p.reward := by
  obtain ⟨i,j,c,q,h1,⟨h2,rfl,-⟩,h3⟩ := top_attained hs (top_ne hs J)
  rw [top_best hs] at h3
  exact ⟨q,c,runs_iff.mpr ⟨idle_iff.mpr h2,h1⟩,WithBot.coe_injective h3⟩

lemma Match.best_le (h : Match s s' V L A H) (J : Bool) : s.best J + A J + H ≤ s'.best J := by
  obtain ⟨p,c,hp,he⟩ := idle_attained h.good J
  obtain ⟨p',c',hp',hle,-⟩ := h.partner idle_six hp (by linarith [h.pos])
  exact (by rw [he]; exact hle : _ ≤ c' + (p'.reward:ℝ)).trans (idle_le h.good' hp')

/-- The class maxima differ by the entry constant and the exit constant. -/
theorem Match.best_eq (h : Match s s' V L A H) (J : Bool) :
    s'.best J = s.best J + A J + H :=
  le_antisymm (by linarith [h.symm.best_le J]) (h.best_le J)

/-- Each option path within 5L of its class maximum has a partner with at least the
same slack-normalized score, and the same steps between the windows. -/
theorem Match.normalized (h : Match s s' V L A H) {o : ZeroOption} (ho : o ∈ sixOptions)
    {p : History} {c : ℝ} (hp : s.Runs o J p c) (hs : s.best J - 5*L ≤ c + p.reward) :
    ∃ p' c', s'.Runs o J p' c' ∧ c + p.reward - s.best J ≤ c' + p'.reward - s'.best J ∧
      p'.restrict (before (-V.u)) (before V.w) = p.restrict (before (-V.u)) (before V.w) := by
  obtain ⟨p',c',h1,h2,h3⟩ := h.partner ho hp hs
  exact ⟨p',c',h1,by rw [h.best_eq]; linarith,h3⟩

end TetrominoDeposition.Exchange.Windows
