/-
Le Chen. Read an ordinary history at new, strictly ordered action times. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Interior.CertLoose

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped ENNReal NNReal

namespace TetrominoDeposition.Shells.Interior

open Cell (AxisZ Tag)

def retime (f : ℝ → ℝ) (d : Decision) : Decision :=
  {d with post := after (f (time d.post))}

def replay (f : ℝ → ℝ) (p : History) : History :=
  {p with steps := p.steps.map (retime f)}

variable {a b t : ℝ} {p : History} {X : AxisZ} {f : ℝ → ℝ}

lemma replay_reward (f : ℝ → ℝ) (p : History) : (replay f p).reward = p.reward := by
  simp only [History.reward,replay,List.map_map]
  rfl

private lemma retime_length {c e : Layer} (l : List Decision)
    (hh : ∀ d ∈ l, (retime f d).post ≤ e ↔ d.post ≤ c) :
    ((l.map (retime f)).takeWhile (fun d => decide (d.post ≤ e))).length =
      (l.takeWhile (fun d => decide (d.post ≤ c))).length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have he := hh u List.mem_cons_self
    have hi := ih fun d hd => hh d (List.mem_cons_of_mem _ hd)
    by_cases h : u.post ≤ c
    · simp [h,he.mpr h,hi]
    · simp [h,mt he.mp h]

lemma replay_site {c e : Layer}
    (hh : ∀ d ∈ p.steps, (retime f d).post ≤ e ↔ d.post ≤ c) :
    (replay f p).site e = p.site c := by
  have hw : (replay f p).word = p.word := by
    simp only [History.word,replay,List.map_map]
    rfl
  rw [History.site,hw]
  exact congrArg (Cell.tracedSites p.word p.start) (retime_length _ hh)

lemma cert_after_le_before {x y : ℝ} : after x ≤ before y ↔ x < y := by
  rw [after,before,Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h|⟨_,h⟩)
    · exact h
    · exact False.elim ((show ¬(2:Fin 3) ≤ 0 by decide) h)
  · exact Or.inl

lemma cert_after_le_after {x y : ℝ} : after x ≤ after y ↔ x ≤ y :=
  ⟨fun h => Prod.Lex.monotone_fst _ _ h,fun h => Selected.after_mono h⟩

lemma cert_after_lt_after {x y : ℝ} : after x < after y ↔ x < y :=
  by rw [← not_le,cert_after_le_after,not_le]

lemma replay_before (hp : Loose X a b p)
    (hs : ∀ s ∈ certTimes p, f s < f t ↔ s < t) :
    (replay f p).site (before (f t)) = p.site (before t) := by
  apply replay_site
  intro d hd
  have he := (hp.action d hd).2.1
  change after (f (time d.post)) ≤ _ ↔ _
  exact cert_after_le_before.trans ((hs _ (certTimes_mem hd)).trans
    (cert_after_le_before.symm.trans (by rw [← he])))

lemma replay_after (hp : Loose X a b p)
    (hs : ∀ s ∈ certTimes p, f s ≤ f t ↔ s ≤ t) :
    (replay f p).site (after (f t)) = p.site (after t) := by
  apply replay_site
  intro d hd
  have he := (hp.action d hd).2.1
  change after (f (time d.post)) ≤ _ ↔ _
  exact cert_after_le_after.trans ((hs _ (certTimes_mem hd)).trans
    (cert_after_le_after.symm.trans (by rw [← he])))

end TetrominoDeposition.Shells.Interior
