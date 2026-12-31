/-
Le Chen. Physical translation and restart preserve the predecessor word. Book, Chapter 16
(E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.CopiesValues
public import TetrominoDeposition.Graphical.Space
public import TetrominoDeposition.Cell.WindIdentities
public import TetrominoDeposition.Cell.FilmOffsets
public import TetrominoDeposition.Cell.MovedRoute

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Function

namespace TetrominoDeposition.Cell.PhysicalConfinement

open Graphical Chord

private lemma roll_route {f : Film} {s : Time} {w : Set Time}
    {x y q : ℤ} {cs : List ℤ}
    (h : Route (frames f) (tape f).2 s y w cs x q) (k : ℤ) :
    Route (frames (roll k f)) (tape (roll k f)).2 s (y+k) w cs (x+k) q := by
  have hv (y : ℤ) (u : Time) : cover (frames (roll k f)) (tape (roll k f)).2 (y+k) u ↔
      cover (frames f) (tape f).2 y u := by
    simpa only [sub_neg_eq_add] using!
      (cover_shift (n := frames f) (b := (tape f).2) (x := y) (u := u) (-k))
  induction h with
  | stop no => exact .stop fun u hu hc => no u hu ((hv _ _).mp hc)
  | @step y w u a g c rest x q hu fire hit last read _ ih =>
    have ht : y+k-(a+k) = y-a := by omega
    rw [← ht]
    refine .step hu ((fire_roll f a k u g).mpr fire) (by rwa [ht])
      (fun v h hc => last v h ((hv _ _).mp hc)) read ?_
    rwa [show a+k+c = a+c+k by omega]

lemma roll_moves (f : Film) (k : ℤ) : Moves (tape f) (tape (roll k f)) 0 k := by
  intro s t _ x y q cs
  simp only [zero_add]
  refine ⟨fun h => roll_route h k, fun h => ?_⟩
  have hr := roll_route (f := roll k f) h (-k)
  rw [roll_sum,neg_add_cancel,roll_zero,add_neg_cancel_right,add_neg_cancel_right] at hr
  exact hr

lemma values_restart {X : Counts × Marks} (h : good X.1) (w t : Time) (z v₀ b ζ K : ℝ) :
    physicalStripValues (resumeAt w X).1 (resumeAt w X).2 0 t z v₀ b ζ K =
      physicalStripValues X.1 X.2 w t z v₀ b ζ K := by
  have hm : Moves (resumeAt w X) X w 0 := by
    intro s r hs x y q cs
    simpa only [add_zero] using (resume_routes h w X.2).2 ⟨(s,r),hs⟩ y cs x q
  simpa only [Int.cast_zero, add_zero] using hm.values t z v₀ b ζ K

end TetrominoDeposition.Cell.PhysicalConfinement
