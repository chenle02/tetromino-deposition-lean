/-
A finite query tree certifies the value at a column. Its children ask
for the values strictly before the most recent cover. No construction
of a global ordering of all the launches on the line is needed.
-/
module

public import TetrominoDeposition.Graphical.Depth

@[expose] public section
noncomputable section

open Function Set

namespace TetrominoDeposition.Graphical

variable {A : Type} {F : Rule A} {n : Counts} {b : Marks} {h : Profile A}
  {s t u : Time} {a x : ℤ} {g : Mark} {w w' : Set Time} {y z : A}

inductive Answer (F : Rule A) (n : Counts) (b : Marks) (s : Time) (h : Profile A) :
    ℤ → Set Time → A → Prop
  | leaf {x : ℤ} {w : Set Time} (none : ∀ v ∈ w, ¬cover n b x v) : Answer F n b s h x w (h x)
  | node {x : ℤ} {w : Set Time} {u : Time} {a : ℤ} {g : Mark} (l : Last n b x w u a g) (v : Profile A)
      (child : ∀ c ∈ readers g, Answer F n b s h (a+c) (Ioo s u) (v c)) :
      Answer F n b s h x w (F g (x-a) v)

lemma answer_bounded (F : Rule A) (hr : regular n) (b : Marks) (h : Profile A)
    (hw : ∀ v ∈ w, v ≤ t) (k : ℕ) (hk : ¬chain n s k x w) :
    ∃ y, Answer F n b s h x w y := by
  classical
  induction k generalizing w x t with
  | zero => exact (hk trivial).elim
  | succ k ih =>
    rcases last_or_none hr b x hw with hn | ⟨u, a, g, hl⟩
    · exact ⟨_, .leaf hn⟩
    have hex (c : ℤ) (hc : c ∈ readers g) :=
      ih (w := Ioo s u) (x := a+c) (t := u) (fun _ hu => hu.2.le) (hl.shorter hk hc)
    let v (c : ℤ) := if hc : c ∈ readers g then (hex c hc).choose else h (a+c)
    refine ⟨_, .node hl v (fun c hc => ?_)⟩
    simpa only [v, dite_eq_left hc] using (hex c hc).choose_spec

lemma answer_exists (F : Rule A) (hn : good n) (b : Marks) (h : Profile A)
    (hw : ∀ v ∈ w, s < v ∧ v ≤ t) (x : ℤ) : ∃ y, Answer F n b s h x w y := by
  obtain ⟨k, hk⟩ := depth_window hn x s hw
  exact answer_bounded F hn.1 b h (fun v hv => (hw v hv).2) _ hk

lemma Answer.unique (hy : Answer F n b s h x w y) (hF : Reads F) (hn : regular n)
    (hz : Answer F n b s h x w z) : y = z := by
  induction hy generalizing z with
  | leaf no =>
    cases hz with
    | leaf => rfl
    | node l => exact (no _ l.mem l.covers).elim
  | node l v _ ih =>
    cases hz with
    | leaf no => exact (no _ l.mem l.covers).elim
    | node l' v' hc =>
      obtain ⟨rfl, rfl, rfl⟩ := l.unique hn l'
      exact hF _ _ l.hit _ _ fun c h => ih c h (hc c h)

lemma Answer.window (hy : Answer F n b s h x w y)
    (same : ∀ u, cover n b x u → (u ∈ w ↔ u ∈ w')) :
    Answer F n b s h x w' y := by
  cases hy with
  | leaf no => exact .leaf fun v hv hc => no v ((same v hc).mpr hv) hc
  | node l v hc =>
    exact .node ⟨(same _ l.covers).mp l.mem, l.fire, l.hit,
      fun u hu hcov => l.maximal u ((same _ hcov).mpr hu) hcov⟩ v hc

lemma Answer.at_last (hy : Answer F n b s h x w y) (hn : regular n)
    (l : Last n b x w u a g) :
    ∃ v : Profile A, y = F g (x-a) v ∧
      ∀ c ∈ readers g, Answer F n b s h (a+c) (Ioo s u) (v c) := by
  cases hy with
  | leaf no => exact (no _ l.mem l.covers).elim
  | node l' v hc =>
    obtain ⟨rfl, rfl, rfl⟩ := l.unique hn l'
    exact ⟨v, rfl, hc⟩

lemma Answer.top {v : Profile Column} {q : Column}
    (hy : Answer deposit n b s v x w q) :
    Answer raise n b s (Graphical.top ∘ v) x w (Graphical.top q) := by
  induction hy with
  | leaf no => exact .leaf no
  | node l p _ ih =>
    rw [deposit_top l.hit]
    exact .node l (Graphical.top ∘ p) ih

end TetrominoDeposition.Graphical
