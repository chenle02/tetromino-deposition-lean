/-
Le Chen. The visit to the windows, from the bounds of X07 at one radius: an option path
of small slack that stays near the cut up to time distance 8r uses both windows and the
region. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Exchange.OptionsTarget
public import TetrominoDeposition.Exchange.MatchTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Exchange.Radii

open Shells
open Shells.Variables (Scales)

private lemma before_mono {a b : ℝ} (h : a ≤ b) : before a ≤ before b := by
  rcases h.lt_or_eq with h | rfl
  · exact Prod.Lex.toLex_le_toLex.2 (Or.inl h)
  · exact le_rfl

private lemma time_mono {a b : Layer} (h : a ≤ b) : time a ≤ time b := by
  rcases Prod.Lex.le_iff.1 h with h | h
  · exact h.le
  · exact h.1.le

/-- `Stays` at the times -hr and hr, and on [-8r,8r] with 2Λ < D, gives `Catches`. -/
theorem stays_catches {S : Scales} {s : System} {L r D h w Λ : ℝ} (hr : 0 < r) (hW : 0 < S.W r)
    (h0 : 0 < h) (hh : h ≤ 8) (hD : 2*Λ < D) (h1 : h*r ≤ s.cut.1) (h2 : h*r ≤ s.rest)
    (H : s.Stays L (8*r) (Λ * S.W r) (h*r) (w * S.W r)) :
    (Match.windows S r D h w).Catches s L := by
  intro o ho J p c hp hc
  have hhr : 0 < h*r := mul_pos h0 hr
  obtain ⟨-, e1, e2⟩ := hp.1
  have hon : ∀ a, IsLayer o a → before (-(h*r)) ≤ a → a ≤ before (h*r) → p.On o a := by
    intro a ha a1 a2
    refine ⟨ha, ?_, ?_⟩
    · rw [e1]; exact (before_mono (neg_le_neg h1)).trans a1
    · rw [e2]; exact a2.trans (before_mono h2)
  have hle : before (-(h*r)) ≤ before (h*r) := before_mono (by linarith)
  have key := H o ho J p c hp hc
  have t1 : time (before (-(h*r))) = -(h*r) := rfl
  have t2 : time (before (h*r)) = h*r := rfl
  refine ⟨?_, ?_, fun a ha a1 a2 => ?_⟩
  · have := (key _ (hon _ (Or.inl rfl) le_rfl hle)).2 (by rw [t1, abs_neg, abs_of_pos hhr])
    change |_ - (0:ℝ)| ≤ _
    rwa [sub_zero]
  · have := (key _ (hon _ (Or.inl rfl) hle le_rfl)).2 (by rw [t2, abs_of_pos hhr])
    change |_ - (0:ℝ)| ≤ _
    rwa [sub_zero]
  · have b1 : -(h*r) ≤ time a := time_mono a1
    have b2 : time a ≤ h*r := time_mono a2
    have := (key a (hon a ha a1 a2)).1 ((abs_le.2 ⟨b1, b2⟩).trans (by gcongr))
    change _ < D/2 * S.W r
    exact this.trans_lt (mul_lt_mul_of_pos_right (by linarith) hW)

end TetrominoDeposition.Exchange.Radii
