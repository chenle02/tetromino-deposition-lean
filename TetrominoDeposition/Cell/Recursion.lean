module

public import TetrominoDeposition.Cell.Rule
public import TetrominoDeposition.Graphical.Arrivals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {i : ℤ} {s t : Time}

lemma silent_iff (hn : regular n) (hst : s ≤ t) :
    (∀ u ∈ Ioc s t, ¬cover n (marks b) i u) ↔ n i s = n i t := by
  have hm := (hn i).2.1
  constructor
  · intro h
    refine (hm hst).antisymm (le_of_not_gt fun hlt => ?_)
    exact h _ ⟨before_arrival hn hlt le_rfl, arrival_horizon _ _ _ _⟩
      (cover_iff.mpr (arrival_spec hn hlt).1)
  · intro he u hu h
    have jump := (cover_iff.mp h).2
    exact jump.not_ge ((hm hu.2).trans (he.ge.trans (hm.le_leftLim hu.1)))

def before (h : ℤ → Time → ℕ) (i : ℤ) (t : Time) : Profile ℕ :=
  fun c => leftLim (h (i+c)) t

lemma at_cell (h : ℤ → Time → ℕ) (e : Bool) :
    CellUpdate e (leftLim (h (i-1)) t) (leftLim (h i) t) (leftLim (h (i+1)) t) (h i t) ↔
      h i t = raise (cell e) 0 (before h i t) := by
  have hrow := (cell_rule e).2.2.2 (before h i t)
  unfold CellUpdate at *
  rw [hrow]
  simp only [before, add_zero, sub_eq_add_neg]

/-- The path predicates agree in both directions, so uniqueness
transfers to all deterministic competitors. -/
lemma recursion (hn : regular n) (h : ℤ → Time → ℕ) :
    FlatPath n b h ↔ Solution raise n (marks b) 0 0 (fun t i => h i t) := by
  constructor
  · intro hp
    refine ⟨?_, fun i => (hp i).2.1, ?_, ?_⟩
    · intro t ht
      have ht' : t = 0 := nonpos_iff_eq_zero.mp ht
      subst t
      exact funext fun i => (hp i).1
    · intro i s t _ hst hquiet
      exact (hp i).2.2.1 s t hst ((silent_iff hn hst).mp hquiet)
    · rintro t ht i _ ⟨hr, rfl⟩ j hj
      rw [marks, (cell_data _).1, Finset.mem_singleton] at hj
      subst j
      rw [add_zero]
      exact (at_cell h _).mp ((hp i).2.2.2 t ht hr.2)
  · rintro ⟨start, cad, quiet, step⟩ i
    refine ⟨congrFun (start 0 le_rfl) i, cad i, ?_, ?_⟩
    · exact fun s t hst he => quiet i s t bot_le hst ((silent_iff hn hst).mpr he)
    · intro t ht hlt
      apply (at_cell h _).mpr
      have hstep := step t ht i _ ⟨⟨ht,hlt⟩,rfl⟩ 0 (by simp [marks, (cell_data _).1])
      rw [add_zero] at hstep
      exact hstep

end TetrominoDeposition.Cell
