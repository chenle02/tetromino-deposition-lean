/-
Le Chen. L:small-words, the middle list of the fast word. Book, Chapter 7.
-/
module

public import TetrominoDeposition.FiniteRing.SmallWordsTarget
public import TetrominoDeposition.Ring.Dynamics
public import TetrominoDeposition.Landing.Offsets

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.FiniteRing.Small

open Graphical TetrominoDeposition.Ring

/-- Reading a floor cell and writing a highest cell earns the whole height. -/
private lemma offsets (g : Mark) :
    ∃ j c : ℤ, j ∈ footprint g ∧ c ∈ readers g ∧ (pieceHeight g : ℝ) ≤ weight g j c := by
  obtain ⟨c, hc⟩ := Landing.exists_floor_offset g.1
  obtain ⟨⟨j, r⟩, hj, he⟩ :=
    (piece g.1).exists_mem_eq_sup ⟨(c, 0), hc⟩ Prod.snd
  change (piece g.1).sup Prod.snd = r at he
  have hr : r ≤ (rows g j).sup id := Finset.le_sup (f := id) (Landing.row_iff.mpr hj)
  have hz := Landing.cost_bound (Landing.support_cost g hc)
  refine ⟨j, c, Landing.in_foot g hj, (step_bounds g c (Landing.in_foot g hc)).1, ?_⟩
  have h : (pieceHeight g : ℤ) ≤ weight g j c := by
    unfold pieceHeight weight
    omega
  exact_mod_cast h

lemma climb {L : ℕ} [NeZero L] {g : Mark} (hw : Landing.width g < L) (n : ℕ) :
    ∃ (v : List (Letter L)) (z : ZMod L), v.map Prod.snd = List.replicate n g ∧
      ∀ f : Surface L, f 0 + (n : ℝ) * (pieceHeight g : ℝ) ≤ run v f z := by
  obtain ⟨j, c, hj, hc, hh⟩ := offsets g
  induction n with
  | zero => exact ⟨[], 0, rfl, fun f => by simp [run]⟩
  | succ n ih =>
    obtain ⟨v, z, hv, hz⟩ := ih
    let a : ZMod L := z - c
    refine ⟨v ++ [(a, g)], a + j, ?_, ?_⟩
    · simp only [List.map_append, List.map_singleton, hv, List.replicate_succ']
    intro f
    rw [run_snoc, on_foot (a := (a, g)) hw hj, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
    have he : a + c = z := sub_add_cancel _ _
    refine le_trans ?_ ((Cell.real_row hj (fun i => run v f (a + i))).2
      (Set.mem_image_of_mem _ hc))
    change _ ≤ run v f (a + c) + (weight g j c : ℝ)
    rw [he]
    exact add_le_add (hz f) hh

end TetrominoDeposition.FiniteRing.Small
