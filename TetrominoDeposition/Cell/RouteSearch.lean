/-
Le Chen. Book, Chapters 4 and 16. Uses the companion's graphical search and clock APIs.
-/
module

public import TetrominoDeposition.Cell.DepthTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {x y z q : ℤ} {J C : Finset ℤ} {s t u r : Time} {m k : ℕ}
variable {b : Marks} {cs : List ℤ} {w : Set Time}

def offsetsFit (b : Marks) (J C : Finset ℤ) :=
  ∀ i j, j ∈ footprint (b i) → ∀ c ∈ readers (b i), j ∈ J ∧ c ∈ C

lemma fits_launch {a c : ℤ} {g : Mark} (h : offsetsFit b J C) (fire : fires n b a u g)
    (hit : y-a ∈ footprint g) (read : c ∈ readers g) : y-a ∈ J ∧ c ∈ C := by
  rw [← fire.2] at hit read
  exact h _ _ hit c read

lemma route_back (fit : offsetsFit b J C) (h : Route n b s y w cs x q) :
    series n s J C cs.length y w := by
  induction h with
  | stop => trivial
  | @step y w u a g c _ _ _ hu fire hit _ read _ ih =>
    obtain ⟨hj,hc⟩ := fits_launch fit fire hit read
    exact ⟨u,hu,y-a,hj,by simpa using fire.1,c,hc,by simpa using ih⟩

/-- Read the backward list in the other order. Carry a continuation
after every possible last launch, including the empty route at s. -/
lemma route_ahead (fit : offsetsFit b J C) (h : Route n b s y w cs x q)
    (hw : w ⊆ Ioc s t) (after : ∀ v, v = s ∨ v ∈ w → ahead n t J C k y v) :
    ahead n t J C (cs.length + k) x s := by
  induction h generalizing k with
  | stop => simpa using after s (.inl rfl)
  | @step y w u a g c rest x q hu fire hit _ read _ ih =>
    obtain ⟨hj,hc⟩ := fits_launch fit fire hit read
    rw [List.length_cons,Nat.succ_add,← Nat.add_succ]
    refine ih (fun v hv => ⟨hv.1,hv.2.le.trans (hw hu).2⟩) ?_
    intro v hv
    have hlt : v < u := hv.elim (fun e => e.symm ▸ (hw hu).1) fun e => e.2
    refine ⟨u,⟨hlt,(hw hu).2⟩,c,hc,by simpa using fire.1,y-a,hj,?_⟩
    simpa using after u (.inr hu)

lemma route_search (fit : offsetsFit b J C) (h : Route n b s y (Ioc s t) cs x q)
    (side : EndFixed) : seek side n J C s t (side.pin x y) cs.length := by
  cases side
  · exact route_back fit h
  · exact route_ahead (k := 0) fit h (Subset.refl _) (fun _ _ => trivial)

end TetrominoDeposition.Cell
