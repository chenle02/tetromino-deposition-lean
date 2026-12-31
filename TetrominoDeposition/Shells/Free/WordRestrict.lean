/-
Le Chen. A restriction keeping every decision keeps both sites and the reward. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Free.WordPad

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Free

open Cell (AxisZ)
open Variables (Scales)
open Interior (certTimes)

variable {X : AxisZ} {p : History} {c d : Layer}

private lemma word_start (h : ∀ e ∈ p.steps, c < e.post) : p.site c = p.start := by
  cases he : p.steps with
  | nil => simp [History.site,History.word,he,Cell.tracedSites]
  | cons e l =>
    have hh := h e (by rw [he]; exact List.mem_cons_self)
    simp [History.site,History.word,he,hh.not_ge,Cell.tracedSites]

lemma word_restrict (hc : Cutting X) (hp : p.Valid X none)
    (h₁ : IsLayer none c) (h₂ : IsLayer none d) (hw : p.Within c d)
    (hh : ∀ e ∈ p.steps, c < e.post ∧ e.post ≤ d) :
    ∃ q : History, q.Across X none c d ∧ q.steps = p.steps ∧
      q.start = p.start ∧ q.finish = p.finish ∧ q.reward = p.reward ∧ q.duration ≤ p.duration := by
  let q := p.restrict c d
  have hq : q.Across X none c d := (hc.1 p none hp c d h₁ h₂ hw).1
  have he : q.steps = p.steps := List.filter_eq_self.mpr fun e h => decide_eq_true (hh e h)
  have hs : q.start = p.start := word_start (fun e h => (hh e h).1)
  have hsite : q.site = p.site := by
    funext u
    simp only [History.site,History.word,hs,he]
  refine ⟨q,hq,he,hs,?_,?_,?_⟩
  · rw [← word_finish hq.1 (hq.2.2.trans_le hw.2.2),hsite]
    rfl
  · rw [History.reward,he]
    rfl
  · exact sub_le_sub (Prod.Lex.monotone_fst _ _ (hq.2.2.trans_le hw.2.2))
      (Prod.Lex.monotone_fst _ _ (hw.1.trans_eq hq.2.1.symm))

end TetrominoDeposition.Shells.Free
