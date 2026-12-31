/-
Le Chen. Subintervals of a path of an exact length around a given one. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Variables.PathCost

@[expose] public section

open Set

namespace TetrominoDeposition.Shells.Intervals

open Cell (AxisZ)
open Variables

variable {X : AxisZ} {p : History} {a b : Layer} {l : ℝ}

lemma before_le {t : ℝ} (h : t ≤ time a) : before t ≤ a := by
  rcases h.eq_or_lt with h | h
  · refine Prod.Lex.le_iff.mpr (.inr ⟨h, ?_⟩)
    exact Fin.zero_le _
  · have h' : time (before t) < time a := h
    exact (earlier h').le

lemma le_after {t : ℝ} (h : time a ≤ t) : a ≤ after t := by
  rcases h.eq_or_lt with h | h
  · refine Prod.Lex.le_iff.mpr (.inr ⟨h, ?_⟩)
    exact Fin.le_last _
  · have h' : time a < time (after t) := h
    exact (earlier h').le

lemma before_ordinary (t : ℝ) : IsLayer none (before t) := .inl rfl
lemma after_ordinary (t : ℝ) : IsLayer none (after t) := .inr (.inl rfl)

/-- Extend to the given length. Both given layers stay inside. -/
lemma extend (hp : p.Valid X none) (ha : p.On none a) (hb : p.On none b)
    (h1 : time b - time a ≤ l) (h2 : l ≤ p.duration) :
    ∃ c d, p.On none c ∧ p.On none d ∧ c ≤ a ∧ b ≤ d ∧ time d - time c = l := by
  have h2' : l ≤ time p.last - time p.first := h2
  have hb1 := time_mono hb.2.1
  have hb2 := time_mono hb.2.2
  rcases le_or_gt (time b - l) (time p.first) with h | h
  · rcases (show time p.first + l ≤ time p.last by linarith).eq_or_lt with h3 | h3
    · exact ⟨p.first, p.last, on_first hp, on_last hp, ha.2.1, hb.2.2, by linarith⟩
    · have h4 : time (after (time p.first + l)) < time p.last := h3
      have h5 : b ≤ after (time p.first + l) := le_after (by linarith)
      exact ⟨p.first, after (time p.first + l), on_first hp,
        ⟨after_ordinary _, hb.2.1.trans h5, (earlier h4).le⟩, ha.2.1, h5,
        by rw [time_after]; ring⟩
  · have h4 : time p.first < time (before (time b - l)) := h
    have h5 : before (time b - l) ≤ a := before_le (by linarith)
    exact ⟨before (time b - l), b, ⟨before_ordinary _, (earlier h4).le, h5.trans ha.2.2⟩, hb, h5,
      le_rfl, by rw [time_before]; ring⟩

end TetrominoDeposition.Shells.Intervals
