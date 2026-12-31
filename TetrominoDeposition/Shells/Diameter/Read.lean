/-
Le Chen. A countable enumeration on every regular marked axis. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.ReadMeas
public import TetrominoDeposition.Shells.Diameter.ReadPair

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X : AxisZ} {p : History} {a b : Layer}

lemma script_countable : Countable Script := inferInstance

lemma probe_countable : Countable Probe := inferInstance

private lemma script_steps (l : List Decision)
    (h : ∀ d ∈ l, ∃ j, Records d j X) :
    ∃ s : List Action, s.map (readDecision X) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons d l ih =>
    obtain ⟨j,hp,ht⟩ := h d List.mem_cons_self
    obtain ⟨s,hs⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have he : readDecision X (j,d.move) = d := by
      cases d
      simp only [readDecision,← hp,← ht]
    exact ⟨(j,d.move)::s,by rw [List.map_cons,he,hs]⟩

lemma readHistory_valid (hX : RegularAxis X) {i : Script} (hi : X ∈ readSet a b i) :
    (readHistory a b i X).Across X none a b :=
  ⟨(checked_iff hX).mp hi,rfl,rfl⟩

/-- No bound on the depth of a search is needed. The history being
represented has its own finite list of decisions. -/
lemma readHistory_iff (hX : RegularAxis X) :
    p.Across X none a b ↔ ∃ i, X ∈ readSet a b i ∧ readHistory a b i X = p := by
  constructor
  · rintro ⟨hp,rfl,rfl⟩
    have h := (checked_iff hX).mpr hp
    obtain ⟨s,hs⟩ := script_steps (X := X) p.steps (fun d hd => by
      obtain ⟨_,j,_,hj⟩ := h.2.2.2.2.1 d hd
      exact ⟨j,hj⟩)
    have he : readHistory p.first p.last (p.start,s) X = p := by
      simp only [readHistory,hs]
    exact ⟨(p.start,s),by change Checked _ _; rw [he]; exact h,he⟩
  · rintro ⟨i,hi,rfl⟩
    exact readHistory_valid hX hi

end TetrominoDeposition.Shells.Diameter
