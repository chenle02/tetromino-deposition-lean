/-
Le Chen. Independent moving strips for one interval of marked clocks. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.EarlyEvents

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval}
  {T t s d l u h : Time} {i j k n : ℕ}
  {c ν a w x y : ℝ} {r v : Time} {o p q z : ℤ} {e : Mark}

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {f g : Film}
  {F G U V : Film → ℝ}
  {b : Bool} {W L : ℕ} {D : Ω → Counts × Marks}

def kick (t s : Time) (p : ℤ) (r : Time) : ℤ :=
  if t < r ∧ r ≤ t+s then p else 0

lemma fire_slide (hf : regular (frames f))
    (hg : regular (frames (slide t s p f))) (hr : 0 < r) :
    fired (slide t s p f) (z+kick t s p r) r e ↔ fired f z r e := by
  by_cases h : t < r
  · by_cases h' : r ≤ t+s
    · rw [kick,ite_eq_left ⟨h,h'⟩,← fire_excerpt hg h h',slide_middle,
        fire_roll,fire_excerpt hf h h']
    rw [kick,ite_eq_right (fun a => h' a.2),add_zero,← fire_late hg (lt_of_not_ge h'),
      slide_late,fire_late hf (lt_of_not_ge h')]
  rw [kick,ite_eq_right (fun a => h a.1),add_zero,← fire_early _ hr (le_of_not_gt h),
    slide_early,fire_early _ hr (le_of_not_gt h)]

def kickAt : SlideList → Time → ℤ
  | [], _ => 0
  | (t,s,p)::v, r => kick t s p r + kickAt v r

lemma kick_append (v u : SlideList) (r : Time) :
    kickAt (v ++ u) r = kickAt v r + kickAt u r := by
  induction v with
  | nil => simp [kickAt]
  | cons a v ih =>
    obtain ⟨t,s,z⟩ := a
    rw [List.cons_append,kickAt,kickAt,ih,add_assoc]

end Chord

end TetrominoDeposition.Cell
