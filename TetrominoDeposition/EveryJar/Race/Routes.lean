/-
Le Chen. T:line-variance (c), the backward search. Book, Chapter 13, reading an arbitrary marked
schedule.
-/
module

public import TetrominoDeposition.EveryJar.Race.Spread
public import TetrominoDeposition.EveryJar.Race.Latest

@[expose] public section
noncomputable section

set_option autoImplicit false

open Set Filter

namespace TetrominoDeposition.EveryJar.Race

open Graphical Cell Cell.Competition

variable {n : Counts} {b : Marks} {s t : Time} {w : Set Time} {z : Key}
  {J : List Key} {Λ : Finset ℤ} {P : JarBoard} {A : ℤ → ℤ → Prop}

/-- Follow a route in the remaining window from any existing site-score pair. -/
def Continue (n : Counts) (b : Marks) (s : Time) (w : Set Time)
    (A : ℤ → ℤ → Prop) (x v : ℤ) : Prop :=
  ∃ y u cs q, A y u ∧ Route n b s y w cs x q ∧ v = u + q

private lemma empty_schedule (hl : ListsWindow n Λ s t w []) :
    Continue (columns n Λ) b s w A = A := by
  have no (y : ℤ) : ∀ u ∈ w, ¬cover (columns n Λ) b y u := by
    rintro u hu ⟨a, g, hf, _⟩
    exact List.not_mem_nil (hl.full a u hu hf.1)
  funext x v
  apply propext
  constructor
  · rintro ⟨y, u, cs, q, ha, hr, rfl⟩
    cases hr with
    | stop => simpa using ha
    | step hu hf hj => exact (no _ _ hu ⟨_, _, hf, hj⟩).elim
  · exact fun h => ⟨x, v, [], 0, h, .stop (no x), (add_zero v).symm⟩

/-- Splitting a schedule peels off exactly one step of a route at a covered
site. Elsewhere there is no step, and the next query has the shorter window. -/
private lemma head_schedule (hn : good n) (hl : ListsWindow n Λ s t w (z :: J)) :
    Continue (columns n Λ) b s w A =
      Continue (columns n Λ) b s (Ioo s (stamp n t z)) (JarStep (b z) z.1 A) := by
  funext x v
  apply propext
  constructor
  · rintro ⟨y, u, cs, q, ha, hr, rfl⟩
    by_cases hy : y - z.1 ∈ footprint (b z)
    · have last := head_last hl hn.1 hy
      cases hr with
      | stop no => exact (no _ last.mem last.covers).elim
      | @step _ _ _ _ _ c rest _ r hu hf hj hm hc ht =>
        obtain ⟨rfl, rfl, rfl⟩ := last.unique (columns_good hn Λ).1 ⟨hu, hf, hj, hm⟩
        refine ⟨z.1 + c, u + weight (b z) (y - z.1) c, rest, r,
          Or.inr ⟨y, u, ha, hy, ?_, ?_⟩, ht, (add_assoc _ _ _).symm⟩
        · rwa [add_sub_cancel_left]
        · rw [add_sub_cancel_left]
    · exact ⟨y, u, cs, q, Or.inl ⟨hy, ha⟩, (skip_head hl hn hy).mp hr, rfl⟩
  · rintro ⟨y, u, cs, q, hs, hr, rfl⟩
    rcases hs with ⟨hy, ha⟩ | ⟨i, r, ha, hi, hy, rfl⟩
    · exact ⟨y, u, cs, q, ha, (skip_head hl hn hy).mpr hr, rfl⟩
    have last := head_last hl hn.1 hi
    refine ⟨i, r, (y - z.1) :: cs, _, ha,
      .step last.mem last.fire last.hit last.maximal hy ?_, add_assoc _ _ _⟩
    rwa [add_sub_cancel]

lemma search_exact (hn : good n) (hl : ListsWindow n Λ s t w J)
    (hp : ExactBoard P A) (b : Marks) :
    ExactBoard (jarSearch P (jarLetters b J)) (Continue (columns n Λ) b s w A) := by
  induction J generalizing w P A with
  | nil =>
    rw [empty_schedule hl]
    exact hp
  | cons z J ih =>
    rw [head_schedule hn hl]
    exact ih (hl.tail hn.1) (spread_exact hp (b z) z.1)

end TetrominoDeposition.EveryJar.Race
