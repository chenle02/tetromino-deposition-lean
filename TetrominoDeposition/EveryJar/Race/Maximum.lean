/-
Le Chen. T:line-variance, E:jar-max. Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.RaceTarget
public import TetrominoDeposition.Cell.PassageValue

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.EveryJar.Race

open Graphical LineVariance

/-- Group the flat path scores by their input site. A missing input has value bottom. -/
private lemma flat_maximum {n : Counts} (hn : good n) (b : Marks) (t : Time) (y : ℤ) :
    IsGreatest (Set.range fun x => Cell.passage n b 0 t x y)
      ((lineHeight n b t y : ℤ) : WithBot ℤ) := by
  have h := (path_formula hn b 0 t bot_le y).2.1 0
  simp only [Pi.zero_apply, Nat.cast_zero, zero_add] at h
  have upper (x q : ℤ) (hq : q ∈ Cell.weightsAt n b 0 t x y) :
      q ≤ (lineHeight n b t y : ℤ) := by
    obtain ⟨cs, hcs⟩ := hq
    exact h.2 ⟨(cs, x, q), hcs, rfl⟩
  constructor
  · obtain ⟨⟨cs, x, q⟩, hcs, he⟩ := h.1
    change q = (lineHeight n b t y : ℤ) at he
    subst q
    refine ⟨x, (Cell.passage_coe hn bot_le).mpr ⟨⟨cs, hcs⟩, ?_⟩⟩
    exact fun {_} hq => upper x _ hq
  · rintro _ ⟨x, rfl⟩
    by_cases hx : Cell.passage n b 0 t x y = ⊥
    · exact hx.le.trans bot_le
    obtain ⟨q, he, hq⟩ := Cell.optimal_weight hn bot_le hx
    exact he.le.trans (WithBot.coe_le_coe.mpr (upper x q hq))

/-- A maximizing input for the larger of the two shifted heights attains the joint maximum. -/
theorem maximum : JarMaximum := by
  intro n hn b t d p
  obtain ⟨⟨i, hi⟩, hu⟩ := flat_maximum hn b t 0
  obtain ⟨⟨j, hj⟩, hv⟩ := flat_maximum hn b t d
  have bound (x : ℤ) : passageBoard n b 0 t d p x ≤
      max ((lineHeight n b t 0 : ℤ) : WithBot ℤ)
        ((lineHeight n b t d : ℤ) + (p : WithBot ℤ)) :=
    max_le_max (hu ⟨x, rfl⟩) (add_le_add (hv ⟨x, rfl⟩) le_rfl)
  refine ⟨?_, by rintro _ ⟨x, rfl⟩; exact bound x⟩
  rcases max_choice ((lineHeight n b t 0 : ℤ) : WithBot ℤ)
      ((lineHeight n b t d : ℤ) + (p : WithBot ℤ)) with hl | hr
  · refine ⟨i, le_antisymm (bound i) ?_⟩
    rw [hl, ← hi]
    exact le_max_left _ _
  · refine ⟨j, le_antisymm (bound j) ?_⟩
    rw [hr, ← hj]
    exact le_max_right _ _

end TetrominoDeposition.EveryJar.Race
