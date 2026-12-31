/-
Le Chen. T:line-variance (c), the backward search. Book, Chapter 13, the latest marked
launch.
-/
module

public import TetrominoDeposition.Cell.EarlierSchedule
public import TetrominoDeposition.Graphical.Paths

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter

namespace TetrominoDeposition.EveryJar.Race

open Graphical Cell Cell.Competition

variable {n : Counts} {b : Marks} {s t : Time} {w w' : Set Time} {z : Key}
  {J : List Key} {Λ : Finset ℤ} {x y v : ℤ} {cs : List ℤ}

private lemma change_window
    (he : ∀ u, cover n b y u → (u ∈ w ↔ u ∈ w')) (hr : Route n b s y w cs x v) :
    Route n b s y w' cs x v := by
  cases hr with
  | stop no => exact .stop fun u hu hc => no u ((he u hc).mpr hu) hc
  | step hu hf hj hm hc ht =>
    exact .step ((he _ ⟨_, _, hf, hj⟩).mp hu) hf hj
      (fun u h h' => hm u ((he _ h').mpr h) h') hc ht

private lemma head_fires (hl : ListsWindow n Λ s t w (z :: J)) (hn : regular n)
    (b : Marks) : fires (columns n Λ) b z.1 (stamp n t z) (b z) := by
  obtain ⟨_, hr, he⟩ := hl.valid z List.mem_cons_self
  obtain ⟨hr', hi⟩ := (columns_ring hn).mp hr
  exact (fires_columns n hi _ _ _).mp ⟨hr', congrArg b he⟩

/-- A covering head of the schedule is forced, including a read of the same site. -/
lemma head_last (hl : ListsWindow n Λ s t w (z :: J)) (hn : regular n)
    (hy : y - z.1 ∈ footprint (b z)) :
    Last (columns n Λ) b y w (stamp n t z) z.1 (b z) := by
  refine ⟨hl.first, head_fires hl hn b, hy, ?_⟩
  rintro u hu ⟨a, g, hf, _⟩
  exact (hl.upper hn hu hf.1).elim (fun h => h.2.le) le_of_lt

/-- Outside its footprint the head can be skipped, even at a reader. -/
lemma skip_head (hl : ListsWindow n Λ s t w (z :: J)) (hn : good n)
    (hy : y - z.1 ∉ footprint (b z)) :
    Route (columns n Λ) b s y w cs x v ↔
      Route (columns n Λ) b s y (Ioo s (stamp n t z)) cs x v := by
  have he : ∀ u, cover (columns n Λ) b y u →
      (u ∈ w ↔ u ∈ Ioo s (stamp n t z)) := by
    rintro u ⟨a, g, hf, hj⟩
    refine ⟨fun hu => ⟨(hl.sub hu).1, ?_⟩, fun hu => hl.down _ hl.first hu⟩
    rcases hl.upper hn.1 hu hf.1 with ⟨_, h⟩ | h
    · subst u
      obtain ⟨rfl, rfl⟩ := same_launch (columns_good hn Λ).1 (head_fires hl hn.1 b) hf
      exact (hy hj).elim
    · exact h
  exact ⟨change_window he, change_window fun u hc => (he u hc).symm⟩

end TetrominoDeposition.EveryJar.Race
