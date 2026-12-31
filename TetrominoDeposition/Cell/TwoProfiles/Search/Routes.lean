/-
Le Chen. Interval clocks: a route of the translated clocks, or of the clocks resumed at a cut,
is a route of the original clocks. Book, Chapter 15 ("divide the time into j intervals … by
translation and fresh clocks").
-/
module

public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.SplitCopies
public import TetrominoDeposition.Graphical.Space

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell.TwoProfiles

open Graphical Cell

/-- Translate a catalogue: site 0 of the result is site d of the input. -/
def shiftCat (d : ℤ) (x : Catalogue) : Catalogue := (shift d x.1, shiftMarks d x.2)

lemma shiftCat_meas (d : ℤ) : Measurable (shiftCat d) :=
  (Measurable.of_eval fun i => measurable_pi_apply (i+d)).comp measurable_fst |>.prodMk
    ((Measurable.of_eval fun p : ℤ × ℕ => measurable_pi_apply (p.1+d, p.2)).comp measurable_snd)

lemma shiftCat_shiftCat (d e : ℤ) (x : Catalogue) :
    shiftCat d (shiftCat e x) = shiftCat (d + e) x := by
  ext <;> simp [shiftCat, shift, shiftMarks, add_assoc, add_comm d e]

lemma atCut_shiftCat (a : Time) (d : ℤ) (x : Catalogue) :
    atCut a (shiftCat d x) = shiftCat d (atCut a x) := by
  rfl

lemma atCut_atCut (a : Time) (x : Catalogue) : atCut a (atCut a x) = atCut a x := by
  refine Prod.ext ?_ ?_
  · funext i r; simp [atCut, stopped]
  · funext p
    simp only [atCut, stopped, min_self]
    split_ifs <;> rfl

variable {n : Counts} {b : Marks} {s : Time}

lemma route_shift {x : ℤ} {w : Set Time} {cs : List ℤ} {y q : ℤ}
    (h : Route n b s x w cs y q) (d : ℤ) :
    Route (shift d n) (shiftMarks d b) s (x - d) w cs (y - d) q := by
  induction h with
  | @stop x w none =>
    exact .stop fun u hu hc => none u hu ((cover_shift d).mp hc)
  | @step x w u a g c rest y z hu fire hit last read tail ih =>
    have fire' : fires (shift d n) (shiftMarks d b) (a - d) u g := by
      change fires n b (a - d + d) u g
      rwa [sub_add_cancel]
    have hit' : x - d - (a - d) ∈ footprint g := by rwa [show x - d - (a - d) = x - a by omega]
    have tail' : Route (shift d n) (shiftMarks d b) s (a - d + c) (Ioo s u) rest (y - d) z := by
      rw [show a - d + c = a + c - d by omega]; exact ih
    have r := Route.step hu fire' hit'
      (fun v hv hc => last v hv ((cover_shift d).mp hc)) read tail'
    rwa [show x - d - (a - d) = x - a by omega] at r

lemma shift_shift_counts (d : ℤ) (n : Counts) : shift (-d) (shift d n) = n := by
  funext i; simp [shift]

lemma shift_shift_marks (d : ℤ) (b : Marks) : shiftMarks (-d) (shiftMarks d b) = b := by
  funext p; simp [shiftMarks]

/-- A weight of the translated clocks from Z to 0 is a weight of the original
clocks from Z + d to d. -/
lemma weights_unshift {t : Time} {d Z q : ℤ} (x : Catalogue)
    (h : q ∈ weightsAt (shiftCat d x).1 (shiftCat d x).2 s t Z 0) :
    q ∈ weightsAt x.1 x.2 s t (Z + d) d := by
  obtain ⟨cs, hr⟩ := h
  have r := route_shift hr (-d)
  change Route (shift (-d) (shift d x.1)) (shiftMarks (-d) (shiftMarks d x.2)) s _ _ cs _ q at r
  rw [shift_shift_counts, shift_shift_marks] at r
  refine ⟨cs, ?_⟩
  rwa [show (0:ℤ) - -d = d by omega, show Z - -d = Z + d by omega] at r

/-- A weight of the clocks resumed at a, over (0, r], is a weight of the
original clocks over (a, a + r]. -/
lemma weights_resume (hn : good n) (a r : Time) {u v q : ℤ}
    (h : q ∈ weightsAt (resumeAt a (n, b)).1 (resumeAt a (n, b)).2 0 r u v) :
    q ∈ weightsAt n b a (a + r) u v := by
  obtain ⟨cs, hr⟩ := h
  have hR := (resume_routes hn a b).2 ⟨(0, r), zero_le (a := r)⟩ v cs u q
  refine ⟨cs, ?_⟩
  have := hR.mp hr
  simpa using this

lemma resume_good (hn : good n) (a : Time) : good (resumeAt a (n, b)).1 :=
  (resume_routes hn a b).1

end TetrominoDeposition.Cell.TwoProfiles
