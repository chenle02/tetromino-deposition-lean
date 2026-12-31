/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.MovedWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {a s t : Time} {n : Counts} {b : Marks} {i x y q : ℤ}
  {g : Mark} {w : Set Time} {cs : List ℤ}

lemma route_restore (hn : regular n) {W : Set Time} (hw : moved a w W)
    (h : Route (elapsed a n) (resumeAt a (n,b)).2 s y w cs x q) :
    Route n b (a+s) y W cs x q := by
  induction h generalizing W with
  | stop no =>
    apply Route.stop
    intro v hv
    obtain ⟨u,hu,rfl⟩ := hw.2 _ hv
    exact fun h => no u hu ((resume_cover hn (hw.1 _ hu).1).mpr h)
  | @step y w u i g c rest x q hu fire hit last read tail ih =>
    obtain ⟨hp,hm⟩ := hw.1 _ hu
    refine .step hm ((resume_fire hn hp).mp fire) hit ?_ read (ih (moved_open _ _ _))
    intro v hv hc
    obtain ⟨r,hr,rfl⟩ := hw.2 _ hv
    exact add_le_add_right (last r hr ((resume_cover hn (hw.1 _ hr).1).mpr hc)) a

lemma route_resume (hn : regular n) {W : Set Time} (hw : moved a w W)
    (h : Route n b (a+s) y W cs x q) :
    Route (elapsed a n) (resumeAt a (n,b)).2 s y w cs x q := by
  induction h generalizing w with
  | stop no =>
    apply Route.stop
    intro v hv
    obtain ⟨hp,hm⟩ := hw.1 _ hv
    exact fun h => no _ hm ((resume_cover hn hp).mp h)
  | @step y W v i g c rest x q hv fire hit last read tail ih =>
    obtain ⟨u,hu,rfl⟩ := hw.2 _ hv
    refine .step hu ((resume_fire hn (hw.1 _ hu).1).mpr fire) hit ?_ read
      (ih (moved_open _ _ _))
    intro r hr hc
    obtain ⟨hp,hm⟩ := hw.1 _ hr
    exact (add_le_add_iff_left a).mp (last _ hm ((resume_cover hn hp).mp hc))

theorem resume_routes (hn : good n) (a : Time) (b : Marks) : ResumeRoutes a n b :=
  ⟨elapsed_good hn a,fun _ _ _ _ _ =>
    ⟨route_restore hn.1 (moved_closed a _ _),route_resume hn.1 (moved_closed a _ _)⟩⟩

end TetrominoDeposition.Cell
