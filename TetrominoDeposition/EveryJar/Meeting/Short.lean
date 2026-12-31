/-
Le Chen. L:jar-meeting, Chapter 13. Recenter a selected trace at its terminal for the C5 short-time
test.
-/
module

public import TetrominoDeposition.EveryJar.AncestryTarget
public import TetrominoDeposition.EveryJar.CandidateTarget
public import TetrominoDeposition.EveryJar.FrequentTimeProofPaths

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.EveryJar.Meeting

open Graphical

def short (μ : Measure Mark) (t : Time) (O : JarHistory) : Prop :=
  O ∈ shortFrequentTime μ Prod.fst Prod.snd t 0

theorem measurableSet_short (μ : Measure Mark) (t : Time) :
    MeasurableSet {O : JarHistory | short μ t O} :=
  shortFrequentTime_measurable μ measurable_fst measurable_snd t 0

variable {n : Counts} {b : Marks} {t : Time} {y x : ℤ}
  {w : Set Time} {l : List (Key × ℤ)}

private lemma path_of_trace (h : jarTrace n b t y w l x) :
    jarPath n b t y w l := by
  induction l generalizing y w with
  | nil =>
    rw [jarTrace] at h
    rw [jarPath]
    exact h.2
  | cons pc l ih =>
    obtain ⟨p, c⟩ := pc
    rw [jarTrace] at h
    rw [jarPath]
    exact ⟨h.1, h.2.1, ih h.2.2.2⟩

theorem path_selected (hp : JarParentPaths) (t : Time) (O : JarHistory)
    (hg : good O.1) (y : ℤ) :
    jarPath O.1 O.2 t y (Ioc 0 t) (jarSelected O.1 O.2 true t y).1 := by
  have h := ((hp _ hg O.2).2 t).1 true
  exact path_of_trace (((h.2.2 y).1 _ (jarSelected O.1 O.2 true t y).2).mpr rfl)

private def moved (d : ℤ) (p : Key) : Key := (p.1 - d, p.2)
private def original (d : ℤ) (p : Key) : Key := (p.1 + d, p.2)
private def moveStep (d : ℤ) (pc : Key × ℤ) : Key × ℤ := (moved d pc.1, pc.2)

private lemma moved_stamp (d : ℤ) (n : Counts) (t : Time) (p : Key) :
    stamp (shift d n) t (moved d p) = stamp n t p := by
  change stamp n t (p.1 - d + d, p.2) = _
  rw [sub_add_cancel]

private lemma moved_mark (d : ℤ) (b : Marks) (p : Key) :
    shiftMarks d b (moved d p) = b p := by
  simp only [moved, shiftMarks, sub_add_cancel]

private lemma visible_original (d : ℤ) (p : Key)
    (h : visible (shift d n) (shiftMarks d b) t (y-d) w p) :
    visible n b t y w (original d p) := by
  refine ⟨h.1, h.2.1, ?_⟩
  change y - (p.1+d) ∈ footprint (shiftMarks d b p)
  rw [show y - (p.1+d) = y - d - p.1 by omega]
  exact h.2.2

private lemma moved_latest (d : ℤ) {p : Key} (h : latest n b t y w p) :
    latest (shift d n) (shiftMarks d b) t (y-d) w (moved d p) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · simp only [moved, shift, sub_add_cancel]
    exact h.1.1
  · rw [moved_stamp]
    exact h.1.2.1
  · rw [moved_mark]
    change y - d - (p.1 - d) ∈ footprint (b p)
    rw [sub_sub_sub_cancel_right]
    exact h.1.2.2
  · intro q hq
    rw [moved_stamp]
    exact h.2 _ (visible_original d q hq)

private lemma moved_path (d : ℤ) (h : jarPath n b t y w l) :
    jarPath (shift d n) (shiftMarks d b) t (y-d) w (l.map (moveStep d)) := by
  induction l generalizing y w with
  | nil =>
    rw [jarPath] at h
    rw [List.map_nil, jarPath]
    exact fun q hq => h _ (visible_original d q hq)
  | cons pc l ih =>
    obtain ⟨p, c⟩ := pc
    rw [jarPath] at h
    simp only [List.map_cons, moveStep, jarPath, moved_stamp, moved_mark]
    refine ⟨moved_latest d h.1, h.2.1, ?_⟩
    rw [show (moved d p).1 + c = p.1 + c - d from by change p.1 - d + c = _; omega]
    exact ih h.2.2

private lemma moved_frequentTime (d : ℤ) (μ : Measure Mark) (n : Counts) (b : Marks)
    (t : Time) (l : List (Key × ℤ)) :
    frequentTime μ (shift d n) (shiftMarks d b) t (l.map (moveStep d)) =
      frequentTime μ n b t l := by
  have head (r : List (Key × ℤ)) :
      jarHeadTime (shift d n) t (r.map (moveStep d)) = jarHeadTime n t r := by
    rcases r with _ | ⟨⟨p, c⟩, r⟩
    · rfl
    · exact moved_stamp d n t p
  induction l with
  | nil => rfl
  | cons pc l ih =>
    obtain ⟨p, c⟩ := pc
    rw [List.map_cons]
    change frequentTime _ _ _ _ ((moved d p, c) :: _) = _
    rw [frequentTime, frequentTime, moved_mark, moved_stamp, head, ih]

theorem long_of_not_short (hp : JarParentPaths) (μ : Measure Mark) (t : Time)
    (O : JarHistory) (hg : good O.1) (y : ℤ) (h : ¬ short μ t (jarMove y O)) :
    (t : ℝ) / 384 ≤ frequentTime μ O.1 O.2 t (jarSelected O.1 O.2 true t y).1 := by
  apply le_of_not_gt
  intro hlt
  apply h
  refine ⟨(jarSelected O.1 O.2 true t y).1.map (moveStep y), ?_, ?_⟩
  · simpa only [sub_self, jarMove] using moved_path y (path_selected hp t O hg y)
  · exact lt_of_eq_of_lt (moved_frequentTime y μ O.1 O.2 t _) hlt

end TetrominoDeposition.EveryJar.Meeting
