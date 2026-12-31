/-
Le Chen. The complete backward route gives an endpoint test of the bin objective. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalExcess.Base
public import TetrominoDeposition.Cell.FixedTailsTilt

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell.PhysicalExcess

open Graphical

/-- At the input face, the earlier route is empty. -/
lemma endpoint_test {n : Counts} {b : Marks} {t : Time} {x q : ℤ}
    (hq : q ∈ weightsAt n b 0 t x 0) (v B τ : ℝ) :
    ((q:ℝ) - (t:ℝ)*v)/B + τ*(|(x:ℝ)|/B^2) ∈ modObjSet n b 0 t v B τ 0 := by
  obtain ⟨cs,hcs⟩ := hq
  have hzero : Route n b 0 x (Ioc 0 0) [] x 0 :=
    Route.stop (fun _ hu => (not_lt_of_ge hu.2 hu.1).elim)
  refine ⟨x,0,q,cs,0,false,x,by simpa using hcs,by simp [sq_nonneg],
    ⟨le_rfl,by simp⟩,?_,by simp⟩
  exact ⟨cs,[],q,0,by simpa using hcs,hzero,(List.append_nil _).symm,(zero_add _).symm⟩

/-- The pointwise bin bound majorizes the normalized score times h B. -/
lemma tilt_le_bin {Ω : Type*} {N : Ω → Counts} {M : Ω → Bits} {ω : Ω}
    {t : Time} {v h B H : ℝ} (hn : good (N ω)) (hh : 0 < h) (hb : 0 < B)
    (he : ∀ u : ℝ, u ∈ modObjSet (N ω) (marks (M ω)) 0 t v B (h*B) 0 → u ≤ H) :
    h*B * tilted N M v h B t 0 ω ≤ H := by
  obtain ⟨x,q,hq,heq⟩ := FixedTails.attain (m := marks (M ω)) hn (initialWindow t) 0 h
  change lineScore (N ω) (marks (M ω)) 0 (initialWindow t) .output h =
      (q:ℝ) + h * ((x:ℝ) - (0:ℤ)) at heq
  rw [Int.cast_zero,sub_zero] at heq
  refine le_trans ?_ (he _ (endpoint_test (t := t) hq v B (h*B)))
  change h * B * ((lineScore (N ω) (marks (M ω)) 0 (initialWindow t) .output h -
    (t:ℝ)*v)/(h*B^2)) ≤ _
  rw [heq]
  calc
    _ = ((q:ℝ) - (t:ℝ)*v)/B + h*B*((x:ℝ)/B^2) := by field_simp; ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (mul_pos hh hb).le) _

end TetrominoDeposition.Cell.PhysicalExcess
