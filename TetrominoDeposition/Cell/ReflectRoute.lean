/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.ReflectStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {s t : Time} {x y i j q : ℤ}
  {w : Set Time} {cs : List ℤ} {u : ℝ} {side : EndFixed}

lemma reflect_route (h : Route n (marks b) s y w cs x q) :
    Route (reflectCounts n) (marks (reflectBits b)) s (-y) w (cs.map Neg.neg) (-x) q := by
  induction h with
  | stop no =>
    exact .stop (fun u hu e => no u hu ((reflect_cover n b _ _).mp e))
  | @step y w u a g c rest x k hu fire hit last read tail ih =>
    have hf := reflect_fire fire
    obtain ⟨_,rfl⟩ := fire
    rw [marks,(cell_data _).1,Finset.mem_singleton,sub_eq_zero] at hit
    subst y
    obtain ⟨hr,hw⟩ := reflect_offsets _ read
    rw [sub_self]
    simp only [List.map_cons]
    have last' : ∀ v ∈ w, cover (reflectCounts n) (marks (reflectBits b)) (-a) v → v ≤ u :=
      fun v hv he => last v hv ((reflect_cover n b a v).mp he)
    have hstep := Route.step (s:=s) hu hf
      (show -a - -a ∈ footprint _ from by simp [marks,(cell_data _).1])
      last' hr (by simpa only [neg_add] using ih : Route (reflectCounts n)
        (marks (reflectBits b)) s (-a + -c) (Ioo s u) (rest.map Neg.neg) (-x) k)
    simpa only [sub_self,marks,hw] using hstep

lemma reflect_weights (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) :
    weightsAt (reflectCounts n) (marks (reflectBits b)) s t x y =
      weightsAt n (marks b) s t (-x) (-y) := by
  ext q
  constructor
  · rintro ⟨cs,h⟩
    exact ⟨_,by simpa only [reflectCounts_twice,reflectBits_twice] using reflect_route h⟩
  · rintro ⟨cs,h⟩
    exact ⟨_,by simpa only [neg_neg] using reflect_route h⟩

end TetrominoDeposition.Cell
