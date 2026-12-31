/-
Le Chen. Path counts and exponential bounds on the line. Book, Chapters 4, 13, 14 and 16.
-/
module

public import TetrominoDeposition.Cell.GreedyVisit
public import TetrominoDeposition.Cell.WordValue

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

variable {w w' : Set Time} {cs : List ℤ} {q c : ℤ} {X : ClockField}

lemma complete_iff (hn : regular n) (hw : w ⊆ Ioc s t) (hc : cs ∈ moveWords k) :
    (∃ x q, Route n (marks allSticky) s y w cs x q) ↔
      visitWord n s cs y w ∧ ¬visitWord n s (cs ++ [0]) y w := by
  induction cs generalizing k w y with
  | nil => exact empty_visit
  | cons c cs ih =>
    rw [List.cons_append]
    have ht := word_length hc
    rw [← ht] at hc
    obtain ⟨h₁,h₂⟩ := moveWords_cons.mp hc
    rcases last_or_none (w:=w) (t:=t) hn (marks allSticky) y
        (fun _ h => (hw h).2) with no | ⟨u,a,g,l⟩
    · constructor
      · rintro ⟨x,q,h⟩
        cases h with
        | step hu hf hit => exact (no _ hu ⟨_,_,hf,hit⟩).elim
      · rintro ⟨⟨u,hu,hg,_⟩,_⟩
        exact (no _ hu (cover_iff.mpr hg)).elim
    · rw [latest_route hn l h₁,visit_latest l,visit_latest l]
      exact ih (fun _ h => ⟨h.1,h.2.le.trans (hw l.mem).2⟩) h₂

lemma word_in_sticky (hn : regular n) (b : Bits) (hc : cs ∈ moveWords k) (y : ℤ) (s t : Time) :
    wordValue y cs ∈ stickyPaths n b s t y ↔
      stair (fieldOf n b) s k (tracedSites cs y) t ∧
      ¬ stair (fieldOf n b) s (k+1) (tracedSites cs y) t := by
  have hr := ((decomposition _ hn b).2 true).1
  have he := complete_iff (t:=t) (s:=s) (y:=y) hr Subset.rfl hc
  have hs : regular (fun i => fieldOf n b (i,true)) := hr
  rw [←word_length hc,←visit_stair hs,←visit_stop hs]
  refine Iff.trans ?_ he
  constructor
  · exact fun h => ⟨_,_,h⟩
  · rintro ⟨x,q,h⟩
    rw [←route_value h]
    exact h

end TetrominoDeposition.Cell
