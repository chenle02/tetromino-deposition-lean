/-
A backward route follows the latest covering launch even when the
column reads itself. Scores live in the integers to allow negative steps.
-/
module

public import TetrominoDeposition.Graphical.Space

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Graphical

variable {n : Counts} {b : Marks} {s u : Time} {x a : ℤ} {g : Mark}
  {w : Set Time} {h : Profile ℕ} {y : ℕ}

def paths (n : Counts) (b : Marks) (s : Time) (x : ℤ) (w : Set Time) :
    Set (List ℤ × ℤ × ℤ) := {p | Route n b s x w p.1 p.2.1 p.2.2}

def extend (g : Mark) (j c : ℤ) (q : List ℤ × ℤ × ℤ) :=
  (c :: q.1, q.2.1, weight g j c + q.2.2)

lemma Last.split_path (l : Last n b x w u a g) (hn : regular n) {p}
    (hp : p ∈ paths n b s x w) :
    ∃ c ∈ readers g, ∃ q ∈ paths n b s (a+c) (Ioo s u), extend g (x-a) c q = p := by
  rcases p with ⟨cs, r, z⟩
  change Route n b s x w cs r z at hp
  cases hp with
  | stop no => exact (no _ l.mem l.covers).elim
  | step hu fire hit last read tail =>
    obtain ⟨rfl, rfl, rfl⟩ := l.unique hn ⟨hu, fire, hit, last⟩
    exact ⟨_, read, (_,_,_), tail, rfl⟩

lemma paths_leaf (no : ∀ v ∈ w, ¬cover n b x v) :
    paths n b s x w = {([], x, 0)} := by
  ext ⟨cs, r, z⟩
  change Route n b s x w cs r z ↔ (cs, r, z) = ([], x, 0)
  constructor
  · intro hp
    cases hp with
    | stop => rfl
    | step hu fire hit => exact (no _ hu ⟨_, _, fire, hit⟩).elim
  · intro he
    cases he
    exact .stop no

theorem Answer.paths_max (hy : Answer raise n b s h x w y) (hn : regular n) :
    (paths n b s x w).Finite ∧
    IsGreatest ((fun p => (h p.2.1 : ℤ) + p.2.2) '' paths n b s x w) (y : ℤ) := by
  induction hy with
  | leaf no =>
    rw [paths_leaf no]
    simp
  | @node x w u a g l v _ ih =>
    obtain ⟨⟨c, hc, he⟩, bound⟩ := raise_max g (x-a) v
    refine ⟨?_, ?_, ?_⟩
    · apply ((readers g).finite_toSet.biUnion fun i hi =>
        (ih i hi).1.image (extend g (x-a) i)).subset
      intro p hp
      obtain ⟨i, hi, q, hq, rfl⟩ := l.split_path hn hp
      exact mem_biUnion hi (mem_image_of_mem _ hq)
    · obtain ⟨⟨cs,r,z⟩, hp, eq⟩ := (ih c hc).2.1
      refine ⟨extend g (x-a) c (cs,r,z),
        Route.step l.mem l.fire l.hit l.maximal hc hp, ?_⟩
      change (h r : ℤ) + z = v c at eq
      change (h r : ℤ) + (weight g (x-a) c + z) = _
      omega
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨i, hi, q, hq, rfl⟩ := l.split_path hn hp
      have lower : (h q.2.1 : ℤ) + q.2.2 ≤ v i := (ih i hi).2.2 (mem_image_of_mem _ hq)
      have upper := bound i hi
      change (h q.2.1 : ℤ) + (weight g (x-a) i + q.2.2) ≤ _
      omega

lemma Answer.flat (hy : Answer raise n b s 0 x w y) (k : ℕ) (hd : ¬chain n s k x w) :
    y + 4 ≤ 4 * k := by
  induction k generalizing x w y with
  | zero => exact (hd trivial).elim
  | succ k ih =>
    cases hy with
    | leaf => change 0 + 4 ≤ 4 * (k+1); omega
    | @node _ _ u a g l v child =>
      obtain ⟨c, hc, he⟩ := (raise_max g (x-a) v).1
      have hw := ((marked_offsets g _ l.hit).2.2.2 c hc).2
      have hv := ih (child c hc) (l.shorter hd hc)
      omega

theorem path_formula (hn : good n) (b : Marks) : PathFormula (flow raise) n b := by
  intro s t _ x
  have ans := fun h => flow_answer reads_raise hn b s h t x
  refine ⟨((ans 0).paths_max hn.1).1, fun h => ((ans h).paths_max hn.1).2, ?_⟩
  intro k hd
  have := (ans 0).flat _ hd
  omega

end TetrominoDeposition.Graphical
